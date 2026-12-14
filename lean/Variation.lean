import Bridges

/- Relative entropy of entanglement in marginal eigenbases, measured in nats. -/
noncomputable section
namespace Pencil.Variation
open Finset Pencil.Physical Pencil.StageD Pencil.Bridges
open scoped ComplexConjugate Matrix InnerProductSpace Topology
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {a b k i j : Type} [Fintype a] [Fintype b] [Fintype k] [Fintype i] [Fintype j]
abbrev V (a b : Type) [Fintype a] [Fintype b] := Bool → AB a b
abbrev Idx (a b : Type) := Bool × (a × b)
abbrev Frame (a b : Type) [Fintype a] [Fintype b] :=
  V a b →ₗ[ℂ] (Idx a b → ℂ)

/-- Finite cone of QA:B product projectors, as quadratic forms. -/
inductive Sep : (V a b → ℝ) → Prop
  | zero : Sep (fun _ => 0)
  | prod (f : Bool → H a) (g : H b) :
    Sep (fun v => ‖∑ q, (inner (pureVec (f q) g) (v q) : ℂ)‖^2)
  | add {P Q} : Sep P → Sep Q → Sep (fun v => P v + Q v)
  | scale {P} (c : ℝ) : 0 ≤ c → Sep P → Sep (fun v => c * P v)

theorem sep_sum (P : i → V a b → ℝ) (h : ∀ l, Sep (P l)) :
    Sep (fun v => ∑ l, P l v) := by
  classical
  suffices hs : ∀ s : Finset i, Sep (fun v => ∑ l ∈ s, P l v) from hs _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Sep.zero (a := a) (b := b))
  | @insert l s hl ih =>
    simp only [sum_insert hl]
    exact Sep.add (h l) ih

theorem single_sep (q : Bool) (f : H a) (g : H b) :
    Sep (fun v : V a b => ‖(inner (pureVec f g) (v q) : ℂ)‖^2) := by
  have e : pureVec (0 : H a) g = 0 := by
    ext ⟨l,m⟩
    simp [pure_apply]
  have h := Sep.prod (fun j => if q = j then f else 0) g
  cases q <;> simpa [Fintype.sum_bool,e] using h

/-- A nonzero unnormalized separable operator. The square coordinate
map preserves the Hilbert sum of squares. Its columns give a unitary. -/
structure Comparator (a b : Type) [Fintype a] [Fintype b] where
  T : Frame a b
  d : Idx a b → ℝ
  parseval : ∀ v, ∑ j, ‖T v j‖^2 = ∑ q, ‖v q‖^2
  nonneg : ∀ j, 0 ≤ d j
  trace : 0 < ∑ j, d j
  sep : Sep (fun v => ∑ j, d j * ‖T v j‖^2)

def wt (x : Bool × k → AB a b) (T : Frame a b) (j : Idx a b) :=
  ∑ l, ‖T (fun q => x (q,l)) j‖^2

def Covers (x : Bool × k → AB a b) (C : Comparator a b) :=
  ∀ j, C.d j = 0 → wt x C.T j = 0

def cost (x : Bool × k → AB a b) (C : Comparator a b) :=
  -entropy (env x) + (∑ j, wt x C.T j) * Real.log (∑ j, C.d j) -
    ∑ j, wt x C.T j * Real.log (C.d j)

def costs (x : Bool × k → AB a b) := {y | ∃ C, Covers x C ∧ cost x C = y}
def ER (x : Bool × k → AB a b) := sInf (costs x)

theorem wt_nonneg (x : Bool × k → AB a b) (T : Frame a b) (l) :
    0 ≤ wt x T l := sum_nonneg fun _ _ => sq_nonneg _

theorem bounded (x : Bool × k → AB a b) : BddBelow (costs x) := by
  refine ⟨-entropy (env x),?_⟩
  rintro _ ⟨C,h,rfl⟩
  unfold cost
  rw [le_sub_iff_add_le, sum_mul]
  apply add_le_add_left
  apply sum_le_sum
  intro l _
  rcases (C.nonneg l).eq_or_lt with e|e
  · rw [h l e.symm,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log e
    (single_le_sum (fun j _ => C.nonneg j) (mem_univ l))) (wt_nonneg _ _ _)

theorem compare {x : Bool × k → AB a b} {C : Comparator a b} (h : Covers x C) :
    ER x ≤ cost x C := csInf_le (bounded x) ⟨C,h,rfl⟩

theorem wt_sum (x : Bool × k → AB a b) (C : Comparator a b) :
    ∑ j, wt x C.T j = ∑ z, ‖x z‖^2 := by
  unfold wt
  rw [sum_comm,Fintype.sum_prod_type,sum_comm (f := fun q l => ‖x (q,l)‖^2)]
  exact sum_congr rfl fun l _ => C.parseval _

theorem unit_sep : Sep (fun v : V a b => ∑ q, ‖v q‖^2) := by
  classical
  apply sep_sum
  intro q
  have e (z : a × b) :
      pureVec (EuclideanSpace.single z.1 (1:ℂ)) (EuclideanSpace.single z.2 (1:ℂ)) =
        EuclideanSpace.single z (1:ℂ) := by
    ext ⟨s,t⟩
    simp [pure_apply,EuclideanSpace.single_apply,Prod.ext_iff]
    split_ifs <;> simp_all
  simp_rw [PiLp.norm_sq_eq_of_L2]
  apply sep_sum
  intro z
  have h := single_sep q (EuclideanSpace.single z.1 (1:ℂ))
    (EuclideanSpace.single z.2 (1:ℂ))
  rw [e z] at h
  simpa [EuclideanSpace.inner_single_left] using h

abbrev BasisAB (a b : Type) [Fintype a] [Fintype b] :=
  OrthonormalBasis (a × b) ℂ (AB a b)

theorem parse (B : BasisAB a b) (v : AB a b) :
    ∑ j, ‖B.repr v j‖^2 = ‖v‖^2 := by
  rw [← PiLp.norm_sq_eq_of_L2,LinearIsometryEquiv.norm_map]

def frame (B : Bool → BasisAB a b) : Frame a b where
  toFun v j := (B j.1).repr (v j.1) j.2
  map_add' v w := by ext j; simp
  map_smul' c v := by ext j; simp

theorem frame_apply (B : Bool → BasisAB a b) (v : V a b) (j : Idx a b) :
    frame B v j = (B j.1).repr (v j.1) j.2 := rfl

theorem frame_parse (B : Bool → BasisAB a b) (v : V a b) :
    ∑ j, ‖frame B v j‖^2 = ∑ q, ‖v q‖^2 := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun q _ => parse (B q) (v q)

theorem block_eval {x : i → AB a b} {p : ℝ} {z : AB a b}
    {B : BasisAB a b} {d : a × b → ℝ} (h : Block x p z B d) (v : AB a b) :
    ∑ j, d j * ‖B.repr v j‖^2 = p * density x v + ‖(inner z v : ℂ)‖^2 := by
  have e := h v v
  have cc (w : AB a b) : (inner v w : ℂ)*inner w v =
      ((‖(inner w v : ℂ)‖^2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,inner_conj_symm,mul_comm]
  have sq (c : ℂ) : conj c*c = ((‖c‖^2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,mul_comm]
  simp_rw [cc,sq,← Complex.ofReal_mul,← Complex.ofReal_sum,
    ← Complex.ofReal_mul,← Complex.ofReal_add] at e
  exact Complex.ofReal_injective e

theorem block_diag {x : i → AB a b} {p : ℝ} {z : AB a b}
    {B : BasisAB a b} {d : a × b → ℝ} (h : Block x p z B d) (j : a × b) :
    d j = p * (∑ l, ‖B.repr (x l) j‖^2) + ‖B.repr z j‖^2 := by
  classical
  have e := block_eval h (B j)
  have he (m) : B.repr (B j) m = if m = j then 1 else 0 := by
    rw [B.repr_apply_apply,orthonormal_iff_ite.mp B.orthonormal]
  have g (v : AB a b) : ‖(inner v (B j) : ℂ)‖ = ‖B.repr v j‖ := by
    rw [B.repr_apply_apply,← inner_conj_symm v,RCLike.norm_conj]
  simp only [density,g] at e
  simpa [he,apply_ite] using e

theorem block_trace {x : i → AB a b} {p : ℝ} {z : AB a b}
    {B : BasisAB a b} {d : a × b → ℝ} (h : Block x p z B d)
    (norm : ∑ l, ‖x l‖^2 = 1) : ∑ j, d j = p + ‖z‖^2 := by
  simp_rw [block_diag h,sum_add_distrib,← mul_sum,parse]
  rw [sum_comm]
  simp_rw [parse,norm,mul_one]

theorem block_cover {x : i → AB a b} {p : ℝ} {z : AB a b}
    {B : BasisAB a b} {d : a × b → ℝ} (h : Block x p z B d) (hp : 0 < p)
    (j : a × b) (e : d j = 0) (l : i) : B.repr (x l) j = 0 := by
  rw [block_diag h] at e
  by_contra hn
  have hl := single_le_sum (f := fun m => ‖B.repr (x m) j‖^2)
    (fun m _ => sq_nonneg _) (mem_univ l)
  have pos := mul_pos hp ((sq_pos_of_pos (norm_pos_iff.mpr hn)).trans_le hl)
  exact (add_pos_of_pos_of_nonneg pos (sq_nonneg _)).ne' e

def slice (x : Bool × k → AB a b) (q : Bool) (B : BasisAB a b) (d : a × b → ℝ) :=
  ∑ l, ∑ j, ‖B.repr (x (q,l)) j‖^2 * Real.log (d j)

theorem slice_formula (x : Bool × k → AB a b) (B : Bool → BasisAB a b)
    (d : Bool → a × b → ℝ) :
    ∑ j, wt x (frame B) j * Real.log (d j.1 j.2) =
      ∑ q, slice x q (B q) (d q) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun q _ => ?_
  unfold wt slice
  simp_rw [sum_mul]
  rw [sum_comm]
  rfl

theorem block_compare (x : Bool × k → AB a b)
    (norm : ∑ l, ‖x l‖^2 = 1) (p : ℝ) (hp : ∀ q, 0 < prob p q)
    (f : i → H a) (g : i → H b)
    (sep : residual x = residual (fun l => pureVec (f l) (g l)))
    (z : Bool → AB a b)
    (hz : ∀ q, Sep (fun v : V a b => ‖(inner (z q) (v q) : ℂ)‖^2))
    (B : Bool → BasisAB a b) (d : Bool → a × b → ℝ)
    (h : ∀ q, Block x (prob p q) (z q) (B q) (d q)) :
    ER x ≤ -entropy (env x) + Real.log (1 + ∑ q, ‖z q‖^2) -
      ∑ q, slice x q (B q) (d q) := by
  let D := fun j : Idx a b => d j.1 j.2
  have tr : ∑ j, D j = 1 + ∑ q, ‖z q‖^2 := by
    rw [Fintype.sum_prod_type]
    simp only [D,block_trace (h _) norm,sum_add_distrib]
    simp [Fintype.sum_bool,prob]
  have nn (j) : 0 ≤ D j := by
    dsimp only [D]
    rw [block_diag (h _)]
    exact add_nonneg (mul_nonneg (hp _).le (sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)
  have cone : Sep (fun v => ∑ j, D j * ‖frame B v j‖^2) := by
    conv => arg 1; ext v; rw [Fintype.sum_prod_type]
    apply sep_sum
    intro q
    change Sep (fun v => ∑ j, d q j * ‖(B q).repr (v q) j‖^2)
    simp_rw [block_eval (h q),sep_form _ _ sep]
    exact Sep.add (Sep.scale _ (hp q).le
      (sep_sum _ (fun l => single_sep q (f l) (g l)))) (hz q)
  let C : Comparator a b := ⟨frame B,D,frame_parse B,nn,by rw [tr]; positivity,cone⟩
  have cov : Covers x C := by
    rintro ⟨q,j⟩ e
    exact sum_eq_zero fun l _ => by
      change ‖(B q).repr (x (q,l)) j‖^2 = 0
      rw [block_cover (h q) (hp q) j e,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  refine (compare cov).trans_eq ?_
  unfold cost
  rw [wt_sum,norm,one_mul]
  dsimp only [C]
  rw [tr]
  exact congrArg (fun t => -entropy (env x) + Real.log (1+∑ q, ‖z q‖^2) - t)
    (slice_formula x B d)

/-- Equality of the spectral sums for complementary marginals. -/
theorem spectra [DecidableEq i] [DecidableEq j]
    (C : Matrix i j ℂ) (d : i → ℝ) (s : j → ℝ)
    (left : C * Cᴴ = Matrix.diagonal (fun l => (d l : ℂ)))
    (right : Cᴴ * C = Matrix.diagonal (fun l => (s l : ℂ))) :
    entropy d = entropy s := by
  have row (l) : ∑ m, ‖C l m‖^2 = d l := by
    apply Complex.ofReal_injective
    have e := congrArg (fun A : Matrix i i ℂ => A l l) left
    simpa [Matrix.mul_apply,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.ofReal_sum] using e
  have col (m) : ∑ l, ‖C l m‖^2 = s m := by
    apply Complex.ofReal_injective
    have e := congrArg (fun A : Matrix j j ℂ => A m m) right
    simpa [Matrix.mul_apply,Complex.star_def,mul_comm,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Complex.ofReal_sum] using e
  have comm : Matrix.diagonal (fun l => (d l : ℂ)) * C =
      C * Matrix.diagonal (fun l => (s l : ℂ)) := by
    rw [← left,← right,Matrix.mul_assoc]
  have term (l m) : ‖C l m‖^2 * Real.log (d l) = ‖C l m‖^2 * Real.log (s m) := by
    by_cases h : C l m = 0
    · simp [h]
    have e := congrArg (fun A : Matrix i j ℂ => A l m) comm
    dsimp only at e
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm (C l m)] at e
    rw [Complex.ofReal_injective (mul_right_cancel₀ h e)]
  unfold entropy
  congr 1
  calc
    _ = ∑ l, ∑ m, ‖C l m‖^2 * Real.log (d l) := by simp_rw [← sum_mul,row]
    _ = _ := by simp_rw [term]; rw [sum_comm]; simp_rw [← sum_mul,col]

theorem complement [DecidableEq i] (x : i → AB a b)
    {d : i → ℝ} {U : i → i → ℂ} (h : Spectrum (gram x) d U)
    {B : BasisAB a b} {s : a × b → ℝ} (hb : Block x 1 0 B s) :
    entropy d = entropy s := by
  classical
  let A : Matrix i (a × b) ℂ := fun l m => B.repr (x l) m
  let W : Matrix i i ℂ := U
  have hu : W * Wᴴ = 1 := by
    ext z w
    simpa [Matrix.mul_apply,Complex.star_def,Matrix.one_apply,W] using h.res z w
  have hv : Wᴴ * W = 1 := Matrix.mul_eq_one_comm.mp hu
  have g : A * Aᴴ = W * Matrix.diagonal (fun l => (d l : ℂ)) * Wᴴ := by
    ext z w
    have e := coords B (x w) (x z)
    rw [← gram_entry,h.decomp] at e
    rw [Matrix.mul_apply,Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply,Matrix.mul_diagonal,Complex.star_def,A,W]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using e
  have f : Aᴴ * A = Matrix.diagonal (fun l => (s l : ℂ)) := by
    ext z w
    have e := hb (B w) (B z)
    have hj (l m) : B.repr (B l) m = if m = l then 1 else 0 := by
      rw [B.repr_apply_apply,orthonormal_iff_ite.mp B.orthonormal]
    simp only [hj,apply_ite,map_one,map_zero,ite_mul,mul_ite,one_mul,zero_mul,mul_zero,
      sum_ite_eq',sum_ite_eq,mem_univ,if_true,inner_zero_right,zero_add,add_zero,
      Complex.ofReal_one] at e
    simp only [Matrix.mul_apply,A,Matrix.conjTranspose_apply,Complex.star_def,
      B.repr_apply_apply,inner_conj_symm,Matrix.diagonal_apply]
    simpa only [eq_comm,mul_comm,mul_one] using e.symm
  apply spectra (Wᴴ * A)
  · rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc,← Matrix.mul_assoc A,g,← Matrix.mul_assoc,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,hv,Matrix.one_mul,Matrix.mul_assoc,hv,Matrix.mul_one]
  · rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc,← Matrix.mul_assoc W,hu,Matrix.one_mul,f]

theorem scaled_block {x : i → AB a b} {B : BasisAB a b} {s : a × b → ℝ}
    (hb : Block x 1 0 B s) (p : ℝ) : Block x p 0 B (fun j => p*s j) := by
  intro v w
  have e := hb v w
  simp only [inner_zero_right,zero_mul,add_zero,Complex.ofReal_one,one_mul] at e ⊢
  simp only [Complex.ofReal_mul,mul_assoc,← mul_sum,e]

theorem normalized_weight (x : i → AB a b) (l : i) (B : BasisAB a b) (j) :
    ‖x l‖^2 * ‖B.repr (normalizeCol x l) j‖^2 = ‖B.repr (x l) j‖^2 := by
  by_cases e : x l = 0
  · simp [e]
  have hn := norm_pos_iff.mpr e
  rw [normalizeCol,map_smul,PiLp.smul_apply,norm_smul,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hn,mul_pow,inv_pow,← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 2 hn.ne'),one_mul]

theorem log_pad {s : ℝ} (h : 0 ≤ s) : Real.log (pad s) = Real.log s := by
  rcases h.eq_or_lt with e|e
  · simp [← e,pad]
  simp [pad,e]

theorem gain_slice (x : Bool × k → AB a b) (p : ℝ) (B : BasisAB a b)
    (d : a × b → ℝ) (hd : ∀ l, 0 ≤ d l) :
    gain (fun l => x (true,l)) p (pad ∘ d)
      (fun l j => B.repr (normalizeCol x (true,l)) j) =
    slice x true B d - ∑ l, ‖x (true,l)‖^2 * Real.log (p*‖x (true,l)‖^2) := by
  unfold gain slice
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_sum]
  simp_rw [← mul_assoc,normalized_weight,Function.comp_apply,log_pad (hd _),
    mul_sub,sum_sub_distrib,← sum_mul,parse]

theorem old_slice [DecidableEq k] (x : Bool × k → AB a b)
    {p : ℝ} {t : k → ℝ} (hp : 0 < p) (ind : Independent x p t)
    {B : BasisAB a b} {d : a × b → ℝ} (h : Block x p 0 B d) :
    slice x true B d = ∑ l, ‖x (true,l)‖^2 * Real.log (p*‖x (true,l)‖^2) := by
  have hd (j) : 0 ≤ d j := by
    rw [block_diag h]
    exact add_nonneg (mul_nonneg hp.le (sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)
  apply sub_eq_zero.mp
  rw [← gain_slice x p B d hd]
  refine sum_eq_zero fun l _ => ?_
  have h0 : Block x p ((↑(0:ℝ) : ℂ) • (0 : AB a b)) B d := by simpa using h
  have e := block_update x hp ind 0 0 h0 l
  apply mul_eq_zero_of_right
  refine sum_eq_zero fun j _ => ?_
  have g := e.eigen j
  simp only [Complex.ofReal_zero,zero_smul,map_zero,PiLp.zero_apply,zero_mul] at g
  rcases mul_eq_zero.mp g with hh|hh
  · have eq := sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hh)
    rw [eq,sub_self,mul_zero]
  · simp [hh]

theorem qmass (x : Bool × k → AB a b) {p : ℝ}
    (hq : ∀ q, (left (gram x) q q).re = prob p q) (q) :
    ∑ l, ‖x (q,l)‖^2 = prob p q := by
  rw [← hq]
  simp only [left,Complex.re_sum,gram_entry,inner_self_eq_norm_sq_to_K]
  exact sum_congr rfl fun l _ => by
    change _ = ((‖x (q,l)‖ : ℂ)^2).re
    rw [← Complex.ofReal_pow,Complex.ofReal_re]

theorem initial [DecidableEq k] (x : Bool × k → AB a b) {p : ℝ}
    (hp : ∀ q, 0 < prob p q) (hq : ∀ q, (left (gram x) q q).re = prob p q)
    {B : BasisAB a b} {s : a × b → ℝ} (hb : Block x 1 0 B s)
    {d : Bool × k → ℝ} {U : Bool × k → Bool × k → ℂ} (h : Spectrum (gram x) d U) :
    initialCost p (env x) d U = -entropy (env x) -
      ∑ q, slice x q B (fun j => prob p q*s j) := by
  have row (q) : ∑ l, joint d U q l = prob p q := by
    unfold joint
    rw [sum_comm]
    simpa only [left,Complex.re_sum,h.diag] using hq q
  have col (l) : ∑ q, joint d U q l = d l := by
    unfold joint
    rw [← Fintype.sum_prod_type (fun z : Bool × k => ‖U z l‖^2*d l),← sum_mul,h.col,one_mul]
  have support (q l) (e : d l = 0) : joint d U q l = 0 := by simp [joint,e]
  let w := fun q j => ∑ l, ‖B.repr (x (q,l)) j‖^2
  have hs (j) : ∑ q, w q j = s j := by
    simpa only [w,Fintype.sum_prod_type,one_mul,inner_zero_left,map_zero,
      PiLp.zero_apply,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero] using
      (block_diag hb j).symm
  have hw (q) : ∑ j, w q j = prob p q := by
    dsimp only [w]
    rw [sum_comm]
    simp_rw [parse,qmass x hq]
  have hn (j) : 0 ≤ s j := by
    rw [← hs]
    exact sum_nonneg fun q _ => sum_nonneg fun _ _ => sq_nonneg _
  have hz (q j) (e : s j = 0) : w q j = 0 :=
    sum_eq_zero fun l _ => by simp [block_cover hb one_pos j e (q,l)]
  have he (q) : slice x q B (fun j => prob p q*s j) =
      ∑ j, w q j * Real.log (prob p q*s j) := by
    dsimp only [slice,w]
    rw [sum_comm]
    simp_rw [sum_mul]
  unfold initialCost
  simp_rw [he]
  rw [product_cost _ _ _ hp h.pos row col support,complement x h hb]
  linarith [product_cost _ _ _ hp hn hw hs hz]

theorem comparisons [DecidableEq k] (x : Bool × k → AB a b) {p : ℝ}
    (hp : 0 < p) (half : p < 1/2)
    (hq : ∀ q, (left (gram x) q q).re = prob p q)
    (f : i → H a) (g : i → H b)
    (sep : residual x = residual (fun l => pureVec (f l) (g l)))
    (d : Bool × k → ℝ) (U : Bool × k → Bool × k → ℂ) (h : Spectrum (gram x) d U) :
    ER x ≤ initialCost p (env x) d U ∧
    (Independent x p (env x) → Feasible x p (initialCost p (env x) d U) (ER x)) := by
  have pos (q) : 0 < prob p q := by unfold prob; split <;> linarith
  have norm : ∑ l, ‖x l‖^2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [qmass x hq]
    simp [Fintype.sum_bool,prob]
  obtain ⟨B,s,hb⟩ := block_exists x 1 0
  have hz (q : Bool) : Sep (fun v : V a b => ‖(inner (0 : AB a b) (v q) : ℂ)‖^2) := by
    simpa using (Sep.zero (a := a) (b := b))
  rw [initial x pos hq hb h]
  constructor
  · have e := block_compare x norm p pos f g sep (fun _ => 0) hz
      (fun _ => B) (fun q j => prob p q*s j) (fun q => scaled_block hb _)
    simpa using e
  intro ind u w r _hr
  intro v
  intro C β hc
  let z : Bool → AB a b := fun q => if q then (r : ℂ) • v else 0
  let F : Bool → BasisAB a b := fun q => if q then C else B
  let D : Bool → a × b → ℝ := fun q => if q then β else fun j => prob p q*s j
  have blocks (q) : Block x (prob p q) (z q) (F q) (D q) := by
    cases q
    · exact scaled_block hb _
    · exact hc
  have admissible (q) : Sep (fun y : V a b => ‖(inner (z q) (y q) : ℂ)‖^2) := by
    cases q
    · exact hz false
    · have he (y : V a b) : ‖(inner (z true) (y true) : ℂ)‖^2 =
          r^2 * ‖(inner v (y true) : ℂ)‖^2 := by
        change ‖(inner ((r : ℂ) • v) _ : ℂ)‖^2 = _
        rw [inner_smul_left,norm_mul,RCLike.norm_conj,Complex.norm_real,
          Real.norm_eq_abs,mul_pow,sq_abs]
      simp_rw [he]
      exact Sep.scale _ (sq_nonneg r) (single_sep true u w)
  have nn (j) : 0 ≤ β j := by
    rw [block_diag hc]
    exact add_nonneg (mul_nonneg hp.le (sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)
  have e := block_compare x norm p pos f g sep z admissible F D blocks
  refine e.trans_eq ?_
  rw [gain_slice x p C β nn,← old_slice x hp ind (scaled_block hb p)]
  simp only [Fintype.sum_bool,z,F,D,if_true,Bool.false_eq_true,if_false,prob,
    norm_zero,zero_pow (by decide : 2 ≠ 0),norm_smul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,v,add_zero,zero_add]
  ring

theorem loss_bound [DecidableEq k] [Nonempty k] (x : Bool × k → AB a b) {p : ℝ}
    (hp : 0 < p) (half : p < 1/2)
    (hq : ∀ q, (left (gram x) q q).re = prob p q)
    (ht : ∀ l, 0 < env x l)
    (f : i → H a) (g : i → H b)
    (sep : residual x = residual (fun l => pureVec (f l) (g l)))
    {loss key reg : ℝ} (rate : loss ≤ key) (publishedKeyBound : key ≤ reg)
    (oneCopy : reg ≤ ER x) :
    loss ≤ ER x ∧ ER x ≤ 2*entropy (prob p) ∧
    (ER x = 2*entropy (prob p) → StructureAt x p) ∧
    (loss = 2*entropy (prob p) → StructureAt x p) := by
  classical
  exact qubit_loss x hp half ht hq (fun _ => rfl) f g sep rate publishedKeyBound oneCopy
    (comparisons x hp half hq f g sep)

theorem trim_sum (x : Bool × k → AB a b) (F : V a b → ℝ) (hz : F 0 = 0) :
    ∑ l, F (fun q => trim x (q,l)) = ∑ l, F (fun q => x (q,l)) := by
  refine Fintype.sum_of_injective (fun m : Active x => m.val)
    Subtype.val_injective _ _ ?_ (fun _ => rfl)
  intro l hl
  have hn : ¬ 0 < env x l := fun e => hl ⟨⟨l,e⟩,rfl⟩
  have he : (fun q => x (q,l)) = 0 := funext (inactive x hn)
  rw [he,hz]

theorem trim_ER (x : Bool × k → AB a b) : ER (trim x) = ER x := by
  have hw (T : Frame a b) (j) : wt (trim x) T j = wt x T j :=
    trim_sum x (fun v => ‖T v j‖^2) (by simp)
  have he : entropy (env (trim x)) = entropy (env x) := by
    unfold entropy
    simp_rw [env_sum]
    congr 1
    exact trim_sum x (fun v => (∑ q, ‖v q‖^2) * Real.log (∑ q, ‖v q‖^2)) (by simp)
  unfold ER costs Covers cost
  simp_rw [hw,he]

theorem model_comparisons [DecidableEq k] {M L : ℕ} {p : ℝ} (hp : 0 < p) (half : p < 1/2)
    {x : Bool × k → AB a b} (hx : x ∈ model a b k M L p) : Comparisons x p (ER x) := by
  have hq (q) : (left (gram (trim x)) q q).re = prob p q := by
    rw [trim_qubit,hx.1.1.1.2,Matrix.diagonal_apply_eq,Complex.ofReal_re]
  obtain ⟨fg,_,hs⟩ := hx.2
  have env_eq : env (trim x) = fun l : Active x => env x l.val := by
    funext l
    rw [env_sum,env_sum]
    rfl
  have e := comparisons (trim x) hp half hq fg.1 fg.2 ((trim_residual x).trans hs.symm)
  rw [trim_ER,env_eq] at e
  exact e

theorem finite_comparator (x : Bool × k → AB a b) (norm : ∑ l, ‖x l‖^2 = 1) :
    (costs x).Nonempty := by
  let T := frame (fun _ => EuclideanSpace.basisFun (a × b) ℂ)
  have par (v) : ∑ j, ‖T v j‖^2 = ∑ q, ‖v q‖^2 := frame_parse _ _
  have hn : 0 < ∑ _j : Idx a b, (1:ℝ) := by
    cases isEmpty_or_nonempty (Idx a b) with
    | inr h => rw [sum_const,card_univ,nsmul_eq_mul,mul_one]; exact Nat.cast_pos.mpr Fintype.card_pos
    | inl h =>
      have e (l : k) := par (fun q => x (q,l))
      simp only [univ_eq_empty,sum_empty] at e
      rw [Fintype.sum_prod_type,sum_comm] at norm
      simp_rw [← e] at norm
      simp at norm
  have hs : Sep (fun v => ∑ j, (1:ℝ)*‖T v j‖^2) := by
    simp_rw [one_mul,par]
    exact unit_sep
  let C : Comparator a b := ⟨T,fun _ => 1,par,fun _ => zero_le_one,hn,hs⟩
  exact ⟨cost x C,C,fun j e => (one_ne_zero e).elim,rfl⟩

def noise (C : Comparator a b) (r : ℝ) (hr : 0 < r) : Comparator a b where
  T := C.T
  d := fun j => C.d j + r
  parseval := C.parseval
  nonneg j := add_nonneg (C.nonneg j) hr.le
  trace := by
    rw [sum_add_distrib]
    exact add_pos_of_pos_of_nonneg C.trace (sum_nonneg fun _ _ => hr.le)
  sep := by
    simp_rw [add_mul,sum_add_distrib,← mul_sum,C.parseval]
    exact Sep.add C.sep (Sep.scale r hr.le unit_sep)

open Filter

def pertCost (x : Bool × k → AB a b) (C : Comparator a b) (r : ℝ) :=
  -entropy (env x) + (∑ j, wt x C.T j) * Real.log (∑ j, (C.d j + r)) -
    ∑ j, wt x C.T j * Real.log (C.d j + r)

theorem noise_limit (x : Bool × k → AB a b) (C : Comparator a b) (h : Covers x C) :
    Tendsto (pertCost x C) (𝓝[>] 0) (𝓝 (cost x C)) := by
  have hi : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hj (l) : Tendsto (fun r => C.d l + r) (𝓝[>] 0) (𝓝 (C.d l)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := C.d l)).add hi
  unfold pertCost cost
  refine (tendsto_const_nhds.add (tendsto_const_nhds.mul
    ((tendsto_finset_sum _ (fun j _ => hj j)).log C.trace.ne'))).sub
      (tendsto_finset_sum _ fun l _ => ?_)
  by_cases e : C.d l = 0
  · simp [h l e,tendsto_const_nhds]
  exact tendsto_const_nhds.mul ((hj l).log e)

abbrev Full (a b : Type) [Fintype a] [Fintype b] :=
  {C : Comparator a b // ∀ j, 0 < C.d j}

theorem approx (x : Bool × k → AB a b) (norm : ∑ l, ‖x l‖^2 = 1)
    (t : ℝ) (ht : ER x < t) : ∃ C : Full a b, cost x C.val < t := by
  obtain ⟨y,⟨C,h,rfl⟩,he⟩ := exists_lt_of_csInf_lt (finite_comparator x norm) ht
  have pos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := eventually_mem_nhdsWithin
  obtain ⟨r,hr,hc⟩ := (pos.and ((noise_limit x C h).eventually (gt_mem_nhds he))).exists
  exact ⟨⟨noise C r hr,fun j => add_pos_of_nonneg_of_pos (C.nonneg j) hr⟩,hc⟩

theorem cost_continuous (C : Comparator a b) :
    Continuous (fun x : Bool × k → AB a b => cost x C) := by
  classical
  have he : Continuous (env (a := a) (b := b) (k := k)) :=
    continuous_pi fun l => Complex.continuous_re.comp
      (continuous_finset_sum _ fun q _ => continuous_gram.matrix_elem (q,l) (q,l))
  have hw (j) : Continuous (fun x : Bool × k → AB a b => wt x C.T j) := by
    apply continuous_finset_sum
    intro l _
    have hl : Continuous (fun x : Bool × k → AB a b => fun q => x (q,l)) :=
      continuous_pi fun q => continuous_apply (q,l)
    exact ((continuous_apply j).comp
      (C.T.continuous_of_finiteDimensional.comp hl)).norm.pow 2
  exact ((continuous_entropy.comp he).neg.add ((continuous_finset_sum _ (fun j _ => hw j)).mul
    continuous_const)).sub (continuous_finset_sum _ (fun j _ => (hw j).mul continuous_const))

theorem uniform [DecidableEq k] {M L : ℕ} {p : ℝ}
    (hp : 0 < p) (half : p < 1/2) (low : (M : ℝ) ≤ 3/p-4) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ model a b k M L p, ER x ≤ 2*entropy (prob p) - ε := by
  apply uniform_gap (compact_model _ _ _) ER (fun C : Full a b => fun x => cost x C.val)
  · exact fun x hx => model_strict hp half low hx (model_comparisons hp half hx)
  · exact fun C => cost_continuous C.val
  · intro x _ C
    exact compare (fun j e => ((C.property j).ne' e).elim)
  · intro x hx t ht
    apply approx x _ t ht
    have hq (q) : (left (gram x) q q).re = prob p q := by
      rw [hx.1.1.1.2,Matrix.diagonal_apply_eq,Complex.ofReal_re]
    rw [Fintype.sum_prod_type]
    simp_rw [qmass x hq]
    simp [Fintype.sum_bool,prob]

def inputCols (x : Bool × k → AB a b) (l : k) : AB Bool (a × b) :=
  (WithLp.equiv 2 _).symm (fun z => x (z.1,l) z.2)

theorem input_gram (x : Bool × k → AB a b) :
    gram (inputCols x) = right (gram x) := by
  ext l m
  simp only [gram,left,right,Bridges.pure,amp,Fintype.sum_prod_type]
  rfl

theorem input_entropy [DecidableEq k] (x : Bool × k → AB a b)
    (diag : right (gram x) = Matrix.diagonal (fun l => right (gram x) l l))
    {B : BasisAB Bool (a × b)} {s : Idx a b → ℝ}
    (h : Block (inputCols x) 1 0 B s) : entropy (env x) = entropy s := by
  apply complement (inputCols x) _ h (U := (1 : Matrix k k ℂ))
  constructor
  · intro l
    rw [env_sum]
    exact sum_nonneg fun _ _ => sq_nonneg _
  · intro z w
    simp [Matrix.one_apply,apply_ite]
  · intro l
    simp [Matrix.one_apply,apply_ite]
  · intro z w
    have e : (env x z : ℂ) = right (gram x) z z := by
      rw [env_sum,right,Complex.ofReal_sum]
      apply sum_congr rfl
      intro q _
      rw [gram_entry,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
      rfl
    rw [input_gram,diag,Matrix.diagonal_apply]
    by_cases hz : z = w
    · subst w
      simp [Matrix.one_apply,apply_ite,e]
    · simp [Matrix.one_apply,apply_ite,hz,Ne.symm hz]


/-- The normalized spectral expression, including zero eigenvalues. -/
theorem normalized_cost {x : Bool × k → AB a b} {C : Comparator a b}
    (h : Covers x C) :
    cost x C = -entropy (env x) -
      ∑ j, wt x C.T j * Real.log (C.d j / ∑ m, C.d m) := by
  have e (j) : wt x C.T j * Real.log (C.d j / ∑ m, C.d m) =
      wt x C.T j * Real.log (C.d j) - wt x C.T j * Real.log (∑ m, C.d m) := by
    by_cases hz : C.d j = 0
    · simp [h j hz]
    rw [Real.log_div hz C.trace.ne',mul_sub]
  unfold cost
  simp_rw [e,sum_sub_distrib,← sum_mul]
  ring

def normalize (C : Comparator a b) : Comparator a b where
  T := C.T
  d := fun j => C.d j / ∑ m, C.d m
  parseval := C.parseval
  nonneg j := div_nonneg (C.nonneg j) C.trace.le
  trace := by rw [← sum_div,div_self C.trace.ne']; exact one_pos
  sep := by
    simp_rw [div_mul_eq_mul_div,← sum_div,div_eq_inv_mul]
    exact Sep.scale _ (inv_nonneg.mpr C.trace.le) C.sep

theorem normalized_compare {x : Bool × k → AB a b} {C : Comparator a b}
    (h : Covers x C) :
    (∑ j, (normalize C).d j) = 1 ∧ Covers x (normalize C) ∧
    cost x (normalize C) = cost x C := by
  have tr : ∑ j, (normalize C).d j = 1 := by
    dsimp only [normalize]
    rw [← sum_div,div_self C.trace.ne']
  refine ⟨tr,?_,?_⟩
  · intro j e
    exact h j ((div_eq_zero_iff.mp e).resolve_right C.trace.ne')
  · rw [normalized_cost h]
    unfold cost
    rw [tr,Real.log_one,mul_zero,add_zero]
    rfl

theorem infimum {x : Bool × k → AB a b} (norm : ∑ l, ‖x l‖^2 = 1)
    (t : ℝ) (ht : ER x < t) :
    ∃ C : Comparator a b, (∑ j, C.d j) = 1 ∧ Covers x C ∧
      mixedCost (wt x C.T) C.d (-entropy (env x))
        (1 / (Fintype.card (Idx a b) : ℝ)) 0 < t := by
  obtain ⟨y,⟨C,h,rfl⟩,he⟩ := exists_lt_of_csInf_lt (finite_comparator x norm) ht
  obtain ⟨tr,cov,eq⟩ := normalized_compare h
  refine ⟨normalize C,tr,cov,?_⟩
  rw [← eq,normalized_cost cov,tr] at he
  simpa [mixedCost] using he

def mix (C : Comparator a b) (r c : ℝ) (hr : 0 < r) (hu : r < 1) (hc : 0 < c) :
    Comparator a b where
  T := C.T
  d := fun j => (1-r)*C.d j + r*c
  parseval := C.parseval
  nonneg j := add_nonneg (mul_nonneg (sub_nonneg.mpr hu.le) (C.nonneg j)) (mul_pos hr hc).le
  trace := by
    rw [sum_add_distrib,← mul_sum]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hu) C.trace)
      (sum_nonneg fun _ _ => (mul_pos hr hc).le)
  sep := by
    simp_rw [add_mul,mul_assoc (1-r),sum_add_distrib,← mul_sum,C.parseval]
    exact Sep.add (Sep.scale _ (sub_nonneg.mpr hu.le) C.sep)
      (Sep.scale _ (mul_pos hr hc).le unit_sep)

theorem mixed_compare (x : Bool × k → AB a b) (C : Comparator a b)
    (tr : ∑ j, C.d j = 1) {r : ℝ} (hr : 0 < r) (hu : r < 1) :
    ER x ≤ mixedCost (wt x C.T) C.d (-entropy (env x))
      (1 / (Fintype.card (Idx a b) : ℝ)) r := by
  have hn : 0 < (Fintype.card (Idx a b) : ℝ) := by
    apply Nat.cast_pos.mpr
    by_contra e
    haveI : IsEmpty (Idx a b) := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos e)
    simp at tr
  let c := 1 / (Fintype.card (Idx a b) : ℝ)
  have hc : 0 < c := one_div_pos.mpr hn
  let D := mix C r c hr hu hc
  have hd : ∑ j, D.d j = 1 := by
    dsimp only [D,mix,c]
    rw [sum_add_distrib,← mul_sum,tr,sum_const,card_univ,nsmul_eq_mul]
    rw [mul_left_comm _ r,one_div,mul_inv_cancel₀ hn.ne']
    ring
  have cov : Covers x D := by
    intro j e
    have hj : 0 < D.d j := add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hu.le) (C.nonneg j)) (mul_pos hr hc)
    exact (hj.ne' e).elim
  refine (compare cov).trans_eq ?_
  rw [normalized_cost cov,hd]
  simp only [div_one]
  rfl

theorem normalized_infimum (x : Bool × k → AB a b) :
    ER x = sInf {y | ∃ C : Comparator a b, (∑ j, C.d j) = 1 ∧ Covers x C ∧
      -entropy (env x) - ∑ j, wt x C.T j * Real.log (C.d j) = y} := by
  unfold ER
  congr 1
  ext y
  constructor
  · rintro ⟨C,h,rfl⟩
    obtain ⟨tr,cov,eq⟩ := normalized_compare h
    refine ⟨normalize C,tr,cov,?_⟩
    rw [← eq,normalized_cost cov,tr]
    simp only [div_one]
  · rintro ⟨C,tr,h,rfl⟩
    exact ⟨C,h,by rw [normalized_cost h,tr]; simp only [div_one]⟩

/-- The gap applies simultaneously to every rate dominated by ER. -/
theorem uniform_loss [DecidableEq k] {M L : ℕ} {p : ℝ}
    (hp : 0 < p) (half : p < 1/2) (low : (M : ℝ) ≤ 3/p-4) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ model a b k M L p, ∀ loss : ℝ, loss ≤ ER x →
      loss ≤ 2*entropy (prob p) - ε := by
  obtain ⟨ε,pos,h⟩ := uniform (a := a) (b := b) (k := k) (L := L) hp half low
  exact ⟨ε,pos,fun x hx _ hl => hl.trans (h x hx)⟩

#print axioms sep_sum
#print axioms single_sep
#print axioms wt_nonneg
#print axioms bounded
#print axioms compare
#print axioms wt_sum
#print axioms unit_sep
#print axioms parse
#print axioms frame_apply
#print axioms frame_parse
#print axioms block_eval
#print axioms block_diag
#print axioms block_trace
#print axioms block_cover
#print axioms slice_formula
#print axioms block_compare
#print axioms spectra
#print axioms complement
#print axioms scaled_block
#print axioms normalized_weight
#print axioms log_pad
#print axioms gain_slice
#print axioms old_slice
#print axioms qmass
#print axioms initial
#print axioms comparisons
#print axioms loss_bound
#print axioms trim_sum
#print axioms trim_ER
#print axioms model_comparisons
#print axioms finite_comparator
#print axioms noise_limit
#print axioms approx
#print axioms cost_continuous
#print axioms uniform
#print axioms input_gram
#print axioms input_entropy
#print axioms normalized_cost
#print axioms normalized_compare
#print axioms infimum
#print axioms mixed_compare
#print axioms normalized_infimum
#print axioms uniform_loss
end Pencil.Variation
