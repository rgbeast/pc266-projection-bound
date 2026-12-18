"""Section 23 witnesses, exact equality example, and strict rank rounding."""
from fractions import Fraction
import numpy as np
import sympy as sp

# A 3 x 3 skew pencil. Its nonzero squared singular values are equal
# for all complex coefficients. The coefficient matrices have norm sqrt(2).
a,b,c,d,t = sp.symbols("a b c d t", real=True)
z,w = a+sp.I*b,c+sp.I*d
X = sp.Matrix([[0,z,w],[-z,0,0],[-w,0,0]])
q = a*a+b*b+c*c+d*d
assert sp.expand((t*sp.eye(3)-X*X.H).det()-t*(t-q)**2) == 0
print("Skew pencil: characteristic polynomial t*(t-q)^2, p=1/2, (3+3)p=3")

# Compute explicit product tests from (2) and the two Hermitian solutions.
# Their maximum is a lower bound on the true supremum, not a sampled upper bound.
rng = np.random.default_rng(266)
def random_matrix(rows,cols):
    return rng.normal(size=(rows,cols))+1j*rng.normal(size=(rows,cols))

def test_pair(X,Y):
    rows,cols = X.shape
    U,s,Vh = np.linalg.svd(X,full_matrices=True)
    s = s[s>1e-10]
    n = len(s)
    lam = s*s
    den = lam[:,None]+lam[None,:]
    Z = U.conj().T@Y@Vh.conj().T
    B = Z[:n,:n]
    tests = [0.]
    tests.extend(np.sum(abs(Z[n:,:])**2,axis=1))
    tests.extend(np.sum(abs(Z[:,n:])**2,axis=0))
    scores = []
    for block in (B,B.conj().T):
        M = block*s
        score = 0.
        for H in ((M+M.conj().T)/2,(M-M.conj().T)/(2j)):
            L = 2*H/den
            vals,W = np.linalg.eigh(L)
            A_diag = lam@(abs(W)**2)
            M_diag = (W.conj().T@M@W).diagonal()
            tests.extend(A_diag+abs(M_diag)**2/A_diag)
            score += np.dot(A_diag,vals**2)
        assert abs(score-np.sum(2*abs(M)**2/den)) < 1e-10
        scores.append(score)
    p = max(tests)
    assert abs(sum(scores)/2-np.linalg.norm(B)**2) < 1e-10
    assert max(scores) <= 2*(n*p-1)+1e-10
    assert (rows+cols)*p >= 3-1e-10
    return p

E = np.array([[0,1,0],[-1,0,0],[0,0,0]],complex)/np.sqrt(2)
F = np.array([[0,0,1],[0,0,0],[-1,0,0]],complex)/np.sqrt(2)
assert abs(test_pair(E,F)-.5)<1e-10
count = 0
for rows,cols in [(2,3),(3,3),(4,6),(5,5),(6,4),(7,8)]:
    for rank in range(1,min(rows,cols)+1):
        for _ in range(20):
            X = random_matrix(rows,rank)@random_matrix(rank,cols)
            X /= np.linalg.norm(X)
            Y = random_matrix(rows,cols)
            Y -= np.vdot(X,Y)*X
            Y /= np.linalg.norm(Y)
            test_pair(X,Y)
            count += 1
print("Complex orthonormal pairs checked:",count)

for p,expected in [(Fraction(3,10),8),(Fraction(1,4),10),(Fraction(1,5),12),
                   (Fraction(1,10),28),(Fraction(1,100),298)]:
    bound = 3/p - 4
    N = max(4, 2*(bound//2 + 1))
    assert N == expected and N > bound
    assert N == 4 or N-2 <= bound
    print(f"p={p}, necessary N >= {N}")

# Distinct check by Hermitian dilation, independent of the block code above.
def dilation(X):
    a,b = X.shape
    return np.block([[np.zeros((a,a)),X],[X.conj().T,np.zeros((b,b))]])

def certify(X,Y):
    F,G = dilation(X),dilation(Y)
    n = len(F)
    f,U = np.linalg.eigh(F)
    g = U.conj().T@G@U
    zero = abs(f)<1e-10
    f[zero] = 0.
    # This route requires the first slice to have maximal rank in the pencil.
    assert np.linalg.norm(g[zero][:,zero])<1e-8
    den = f[:,None]**2+f[None,:]**2
    C = np.divide(2*g*f,den,out=np.zeros_like(g),where=den>0)
    value = 2*np.vdot(C,g*f).real - .5*np.sum(den*abs(C)**2)
    assert abs(value-np.linalg.norm(G)**2)<1e-8
    C = U@C@U.conj().T
    bound = 0.
    total = 0.
    for L,phase in [((C+C.conj().T)/2,1),((C-C.conj().T)/(2j),-1j)]:
        ts,Q = np.linalg.eigh(L)
        for t,u in zip(ts,Q.T):
            v = F@u
            alpha = np.vdot(v,v).real
            m = np.vdot(u,G@v)
            total += 2*t*(phase*m).real - t*t*alpha
            if alpha>1e-15:
                v = v/np.sqrt(alpha)
                # Reconstruct a realizable norm lower bound by a complex slice.
                xy = np.array([np.vdot(u,Z@v) for Z in (F,G)])
                c = xy.conj()/np.linalg.norm(xy)
                norms = [np.linalg.norm(c[0]*X+c[1]*Y,2)**2,
                         np.linalg.norm(c[0].conj()*X+c[1].conj()*Y,2)**2]
                assert max(norms)+1e-8 >= np.vdot(xy,xy).real
                bound = max(bound,*norms)
    assert abs(total-value)<1e-7 and n*bound>=3-1e-7
    return bound

def unitary(n):
    return np.linalg.qr(random_matrix(n,n))[0]

def blocks(h,k):
    s = h+k
    X = np.eye(s+k,s+h,dtype=complex)
    X[s:,s:] = 0
    Y = np.zeros_like(X)
    Y[:h,s:] = np.eye(h)
    Y[s:,h:s] = np.eye(k)
    P,Q,R = unitary(s+k),unitary(s+h),unitary(2)
    return [P@(z*X+w*Y)@Q/np.sqrt(s) for z,w in R]

def recover_blocks(X, Y):
    """Recover the two unitary bases using only the normalized slices."""
    a,b = X.shape
    scale = np.sqrt((a+b)/3)
    X,Y = scale*X,scale*Y
    def centers(P):
        values,cols = np.linalg.eigh(P)
        assert np.linalg.norm(values*(1-values)) < 1e-9
        return cols[:,values > .5]
    L = centers(X@X.conj().T + Y@Y.conj().T - np.eye(a))
    R = centers(X.conj().T@X + Y.conj().T@Y - np.eye(b))
    h,k = L.shape[1],R.shape[1]
    left = np.column_stack((L,X@R,Y@R))
    right = np.column_stack((R,X.conj().T@L,Y.conj().T@L))
    for basis,n in [(left,a),(right,b)]:
        assert basis.shape == (n,n)
        assert np.linalg.norm(basis.conj().T@basis - np.eye(n)) < 1e-9
    for j,Z in enumerate((X,Y)):
        canonical = np.zeros_like(Z)
        canonical[:h,k+j*h:k+(j+1)*h] = np.eye(h)
        canonical[h+j*k:h+(j+1)*k,:k] = np.eye(k)
        assert np.linalg.norm(left.conj().T@Z@right - canonical) < 1e-9
    return h,k

def check_projection(X, Y, s):
    # The physical product is u tensor conjugate(v). The right SVD factor
    # already contains the conjugation. Use an explicit projector in pair coordinates.
    columns = np.column_stack((X.ravel(),Y.ravel()))
    P = columns @ columns.conj().T
    assert np.linalg.norm(P@P-P) < 1e-10
    for z,w in [(1,0),(0,1),(3+2j,1-7j)]:
        Z = (z*X+w*Y)/np.sqrt(abs(z)**2+abs(w)**2)
        U,sigma,Vh = np.linalg.svd(Z,full_matrices=False)
        u,v = U[:,0],Vh[0].conj()
        product = np.kron(u,v.conj())
        assert abs(np.vdot(product,Z.ravel())-np.vdot(u,Z@v)) < 1e-10
        projected = P@product
        value = np.vdot(product,projected)
        assert abs(value - np.vdot(projected,projected)) < 1e-10
        assert abs(value - sigma[0]**2) < 1e-10
        assert abs(value - 1/s) < 1e-10

for s in range(1,10):
    for h in range(s+1):
        X,Y = blocks(h,s-h)
        assert recover_blocks(X,Y) == (h,s-h)
        check_projection(X,Y,s)
        assert abs(test_pair(X,Y)-1/s)<1e-9
        assert abs(certify(X,Y)-1/s)<1e-9
        assert np.linalg.norm(Y@X.conj().T@Y)<1e-9
        for z,w in [(1,0),(0,1),(3+2j,1-7j)]:
            sv = np.linalg.svd(z*X+w*Y,compute_uv=False)
            assert np.allclose(sv[:s]**2,(abs(z)**2+abs(w)**2)/s)
            assert np.linalg.norm(sv[s:])<1e-9
print("Projection expectations on rotated equality types: 162 passed")
print("Recovered both orthonormal bases and both canonical slices: 54 passed")
print("Rotated equality types, all h+k from 1 through 9: 54 passed")
for a,b in [(1,2),(2,2),(3,5),(5,3),(4,6),(5,5),(7,8)]:
    for _ in range(20):
        U = np.linalg.qr(random_matrix(a*b,2))[0]
        certify(*U.T.reshape(2,a,b))
print("Independent dilation witness on generic pairs: 140 passed")

# Stage C. Exact rank changes after rectangular embeddings of a diagonal pencil.
from itertools import combinations
def check_rank_changes():
    A = sp.eye(4).col_join(sp.Matrix([[1, 2, sp.I, -1]]))
    B = sp.eye(4).col_join(sp.Matrix([[2, 1, 3, sp.I], [sp.I, 0, 0, 1]]))
    x = sp.Matrix([1, 0, sp.I, 2])
    y = sp.Matrix([sp.I, 1, -1, 1])
    ratios = {y[i]/x[i] for i in range(4) if x[i] != 0}
    assert 0 not in ratios
    def rank_at(t):
        return (A * sp.diag(*(y-t*x)) * B.H).rank()
    assert rank_at(0) == 4
    for t in ratios:
        assert 0 < rank_at(t) < rank_at(0)
    return len(ratios)

# Four independent diagonal products, one repeated product and one zero product.
# Check every choice of deleted indices, including lists with redundant vectors.
def check_deletions():
    units = [sp.eye(4)[:,i] for i in range(4)]
    generators = units + [units[1], sp.zeros(4,1)]
    count = 0
    for dim in range(2,5):
        sector = sp.Matrix(4,dim,lambda i,j: (i+1)**j)
        assert sector.rank() == dim
        for dropped in combinations(range(len(generators)),dim-2):
            kept = sp.Matrix.hstack(*(v for i,v in enumerate(generators) if i not in dropped))
            assert dim + kept.rank() - sector.row_join(kept).rank() >= 2
            count += 1
    return count

print("Exact diagonal rank drops:",check_rank_changes())
print("Exact sector intersections with redundant products:",check_deletions())
