import StageC
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.LinearAlgebra.TensorProduct.Basis

/- Stage D. Projections on a bipartite Hilbert space in product coordinates. -/
noncomputable section
namespace Pencil.StageD
open Matrix Finset Complex FiniteDimensional Pencil.StageA Pencil.StageB
open scoped Matrix ComplexConjugate TensorProduct
variable {a b : Type} [Fintype a] [Fintype b]

abbrev H (ι : Type) [Fintype ι] := EuclideanSpace ℂ ι

def vec : Matrix a b ℂ ≃ₗ[ℂ] H (a × b) where
  toFun X := (WithLp.equiv 2 _).symm (fun ij => X ij.1 ij.2)
  invFun x := fun i j => x (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem vec_apply (X : Matrix a b ℂ) (i : a) (j : b) : vec X (i,j) = X i j := rfl

def matrices (E : Submodule ℂ (H (a × b))) :=
  E.map (vec (a := a) (b := b)).symm.toLinearMap

theorem mem_matrices {E : Submodule ℂ (H (a × b))} {X : Matrix a b ℂ} :
    X ∈ matrices E ↔ vec X ∈ E := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx
  · exact fun h => ⟨_,h,rfl⟩

theorem dimension (E : Submodule ℂ (H (a × b))) :
    finrank ℂ (matrices E) = finrank ℂ E := by
  exact LinearEquiv.finrank_map_eq vec.symm E

theorem vec_norm (X : Matrix a b ℂ) : ‖vec X‖ ^ 2 = frob X ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, frob_sq, Fintype.sum_prod_type]
  simp only [vec_apply, energy, Complex.normSq_eq_norm_sq]

theorem vec_inner (X Y : Matrix a b ℂ) : inner (vec X) (vec Y) = ip X Y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  rfl

def tensorCoords : (H a ⊗[ℂ] H b) ≃ₗ[ℂ] H (a × b) :=
  (Basis.tensorProduct (EuclideanSpace.basisFun a ℂ).toBasis
    (EuclideanSpace.basisFun b ℂ).toBasis).equivFun.trans (WithLp.linearEquiv 2 ℂ _).symm

def pureVec (u : H a) (v : H b) : H (a × b) := tensorCoords (u ⊗ₜ[ℂ] v)

theorem pure_apply (u : H a) (v : H b) (i : a) (j : b) :
    pureVec u v (i,j) = u i * v j := by
  unfold pureVec tensorCoords
  simp [Basis.equivFun_apply,Basis.tensorProduct_repr_tmul_apply,
    OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr,mul_comm]

def bar (v : H b) : H b := (WithLp.equiv 2 _).symm (fun j => conj (v j))

theorem bar_apply (v : H b) (j : b) : bar v j = conj (v j) := rfl

theorem bar_bar (v : H b) : bar (bar v) = v := by
  ext j
  simp [bar_apply]

theorem bar_norm (v : H b) : ‖bar v‖ = ‖v‖ := by
  have e : ‖bar v‖^2 = ‖v‖^2 := by
    simp [PiLp.norm_sq_eq_of_L2,bar_apply]
  nlinarith [norm_nonneg (bar v),norm_nonneg v]

theorem pure_outer (u : H a) (v : H b) :
    pureVec u (bar v) = vec (vecMulVec (fun i => u i) (fun j => conj (v j))) := by
  ext ⟨i,j⟩
  rw [pure_apply,bar_apply,vec_apply,vecMulVec_apply]

theorem pure_inner (u : H a) (v : H b) (X : Matrix a b ℂ) :
    inner (pureVec u (bar v)) (vec X) = entry X u v := by
  rw [pure_outer,vec_inner]
  simp only [ip,entry,vecMulVec_apply,_root_.map_mul,conj_conj]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem mass_eq (u : H a) : mass u = ‖u‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [mass,Complex.normSq_eq_norm_sq]

theorem pure_ip (u x : H a) (v y : H b) :
    inner (pureVec u v) (pureVec x y) = (inner u x : ℂ) * (inner v y : ℂ) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fintype.sum_prod_type,
    Pi.star_apply,Complex.star_def]
  rw [sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  change conj (pureVec u v (i,j)) * pureVec x y (i,j) = conj (u i) * x i * (conj (v j) * y j)
  rw [pure_apply, pure_apply, _root_.map_mul]
  ring

/- The operator norm is attained by a pair of unit vectors. Starting with
   a nonzero matrix avoids assumptions on the two finite index types. -/
variable [DecidableEq b]

theorem entry_attained (X : Matrix a b ℂ) (hx : 0 < spectralNorm X) :
    ∃ (u : H a) (v : H b), ‖u‖=1 ∧ ‖v‖=1 ∧
      normSq (entry X u v) = spectralNorm X ^ 2 := by
  let L : H b →L[ℂ] H a := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin X)
  have he : spectralNorm X = ‖L‖ := Matrix.l2_opNorm_def X
  rw [he] at hx ⊢
  have hn : ∃ w, L w ≠ 0 := by
    by_contra! h
    have e : L = 0 := by ext w; simp [h]
    simp [e] at hx
  obtain ⟨w,hw⟩ := hn
  have unit {ι : Type} [Fintype ι] {z : H ι} (hz : ‖z‖ ≠ 0) :
      ‖((‖z‖:ℂ)⁻¹) • z‖ = 1 := by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
        _root_.abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ hz]
  have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr (by intro e; simp [e] at hw)
  have hs : (Metric.sphere (0 : H b) 1).Nonempty :=
    ⟨_,by rw [Metric.mem_sphere,dist_zero_right]; exact unit hw'⟩
  obtain ⟨v,hv,hm⟩ := (isCompact_sphere (0 : H b) 1).exists_isMaxOn hs
    L.continuous.norm.continuousOn
  rw [Metric.mem_sphere,dist_zero_right] at hv
  have eq : ‖L‖ = ‖L v‖ := by
    refine le_antisymm (L.opNorm_le_bound' (norm_nonneg _) ?_) (by simpa [hv] using L.le_opNorm v)
    intro z hz
    have h : ‖L (((‖z‖:ℂ)⁻¹) • z)‖ ≤ ‖L v‖ :=
      hm (show ((‖z‖:ℂ)⁻¹) • z ∈ Metric.sphere (0 : H b) 1 by
        rw [Metric.mem_sphere,dist_zero_right]; exact unit hz)
    rw [_root_.map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      _root_.abs_of_nonneg (norm_nonneg _),inv_mul_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) hz.symm)] at h
    rwa [mul_comm]
  let u := ((‖L v‖:ℂ)⁻¹) • L v
  have hn' : ‖L v‖ ≠ 0 := by rw [← eq]; exact hx.ne'
  refine ⟨u,v,unit hn',hv,?_⟩
  have ipEq : entry X u v = inner u (L v) := by
    change entry X u v = inner u (Matrix.toEuclideanLin X v)
    rw [entry_mat,EuclideanSpace.inner_eq_star_dotProduct,Matrix.toEuclideanLin_apply]
    rfl
  have ips : inner u (L v) = (‖L v‖:ℂ) := by
    dsimp only [u]
    rw [inner_smul_left,inner_self_eq_norm_sq_to_K]
    simp [sq,← mul_assoc,hn']
  rw [ipEq,ips,normSq_ofReal,eq,pow_two]

/- Orthogonal projection in the Hilbert space of product coordinates. -/
def project (E : Submodule ℂ (H (a × b))) (x : H (a × b)) : H (a × b) :=
  orthogonalProjection E x

omit [DecidableEq b] in
theorem proj_mem (E : Submodule ℂ (H (a × b))) (x : H (a × b)) :
    project E x ∈ E := (orthogonalProjection E x).property

omit [DecidableEq b] in
theorem proj_ip (E : Submodule ℂ (H (a × b))) (x y : H (a × b)) (hy : y ∈ E) :
    (inner x y : ℂ) = inner (project E x) y := by
  have e := orthogonalProjection_inner_eq_zero x y hy
  rw [inner_sub_left] at e
  exact sub_eq_zero.mp e

omit [DecidableEq b] in
theorem expectation (E : Submodule ℂ (H (a × b))) (x : H (a × b)) :
    inner x (project E x) = ((‖project E x‖^2:ℝ):ℂ) := by
  rw [proj_ip E x _ (proj_mem E x),inner_self_eq_norm_sq_to_K,ofReal_pow]
  rfl

def UnitProduct (x : H (a × b)) : Prop :=
  ∃ (u : H a) (v : H b), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ x = pureVec u v

def expectations (E : Submodule ℂ (H (a × b))) : Set ℝ :=
  {p | ∃ x, UnitProduct x ∧ p = (inner x (project E x) : ℂ).re}

def amplitudes (E : Submodule ℂ (H (a × b))) : Set ℝ :=
  {p | ∃ x y, UnitProduct x ∧ UnitProduct y ∧ p = ‖(inner x (project E y) : ℂ)‖}

def sOne (E : Submodule ℂ (H (a × b))) : ℝ := sSup (amplitudes E)

def ratios (E : Submodule ℂ (H (a × b))) : Set ℝ :=
  {p | ∃ X ∈ matrices E, X ≠ 0 ∧ p = spectralNorm X ^ 2 / frob X ^ 2}


/- First maximize over the matrix variable, then over product vectors. -/
theorem proj_upper (E : Submodule ℂ (H (a × b))) {p : ℝ} (hp : 0 ≤ p)
    (cap : ∀ X ∈ matrices E, spectralNorm X ^ 2 ≤ p * frob X ^ 2)
    {x : H (a × b)} (hx : UnitProduct x) : ‖project E x‖^2 ≤ p := by
  obtain ⟨u,v,hu,hv,rfl⟩ := hx
  let y := pureVec u v
  let Z : Matrix a b ℂ := vec.symm (project E y)
  have hz : vec Z = project E y := vec.apply_symm_apply _
  have mem : Z ∈ matrices E := mem_matrices.mpr (hz.symm ▸ proj_mem E y)
  have h := entry_bound Z u (bar v)
  rw [← pure_inner,bar_bar,hz,mass_eq,mass_eq,bar_norm,hu,hv,one_pow,mul_one,mul_one] at h
  change normSq (inner y (project E y)) ≤ _ at h
  rw [expectation,normSq_ofReal] at h
  have g := h.trans (cap Z mem)
  rw [← vec_norm,hz] at g
  rcases (sq_nonneg ‖project E y‖).eq_or_lt with he|he
  · exact he ▸ hp
  · exact le_of_mul_le_mul_right g he

omit [DecidableEq b] in
theorem proj_lower (E : Submodule ℂ (H (a × b))) {X : Matrix a b ℂ}
    (ex : X ∈ matrices E) (hx : frob X = 1) (u : H a) (v : H b) :
    normSq (entry X u v) ≤ ‖project E (pureVec u (bar v))‖^2 := by
  rw [← pure_inner, proj_ip E _ _ (mem_matrices.mp ex),normSq_eq_norm_sq]
  have h := pow_le_pow_left (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ)
    (project E (pureVec u (bar v))) (vec X)) 2
  rwa [mul_pow,vec_norm,hx,one_pow,mul_one] at h

omit [DecidableEq b] in
theorem amp_upper (E : Submodule ℂ (H (a × b))) {p : ℝ}
    (h : ∀ x, UnitProduct x → ‖project E x‖^2 ≤ p) :
    ∀ z ∈ amplitudes E, z ≤ p := by
  rintro _ ⟨x,y,hx,hy,rfl⟩
  rw [proj_ip E x _ (proj_mem E y)]
  apply (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
  nlinarith [h x hx,h y hy,sq_nonneg (‖project E x‖ - ‖project E y‖)]

omit [DecidableEq b] in
theorem amp_mem (E : Submodule ℂ (H (a × b))) {x : H (a × b)} (hx : UnitProduct x) :
    ‖project E x‖^2 ∈ amplitudes E := by
  refine ⟨x,x,hx,hx,?_⟩
  rw [expectation,Complex.norm_real,Real.norm_eq_abs,_root_.abs_of_nonneg (sq_nonneg _)]

theorem maxima (E : Submodule ℂ (H (a × b))) (hdim : 2 ≤ finrank ℂ E) :
    IsGreatest (amplitudes E) (sOne E) ∧ IsGreatest (expectations E) (sOne E) ∧
    IsGreatest (ratios E) (sOne E) ∧
    (∀ X ∈ matrices E, spectralNorm X ^ 2 ≤ sOne E * frob X ^ 2) ∧
    3 ≤ ((Fintype.card a : ℝ) + Fintype.card b) * sOne E := by
  obtain ⟨X,ex,hx,cap,bd⟩ := attained (matrices E) (by rwa [dimension])
  let p := spectralNorm X ^ 2
  have pos : 0 < spectralNorm X := by
    refine (op_pos X).lt_of_ne ?_
    intro e
    rw [← e] at bd
    norm_num at bd
  obtain ⟨u,v,hu,hv,he⟩ := entry_attained X pos
  let x := pureVec u (bar v)
  have unit : UnitProduct x := ⟨u,bar v,hu,by rw [bar_norm,hv],rfl⟩
  have up : ∀ y, UnitProduct y → ‖project E y‖^2 ≤ p :=
    fun _ hy => proj_upper E (sq_nonneg _) cap hy
  have eq : ‖project E x‖^2 = p :=
    le_antisymm (up x unit) (he.ge.trans (proj_lower E ex hx u v))
  have ag : IsGreatest (amplitudes E) p :=
    ⟨eq ▸ amp_mem E unit,fun _ hz => amp_upper E up _ hz⟩
  have top : sOne E = p := ag.csSup_eq
  rw [top]
  refine ⟨ag,⟨⟨x,unit,?_⟩,?_⟩,⟨⟨X,ex,?_,?_⟩,?_⟩,cap,bd⟩
  · rw [expectation, ofReal_re, eq]
  · rintro _ ⟨y,hy,rfl⟩
    rw [expectation, ofReal_re]
    exact up y hy
  · intro e
    rw [e,op_zero] at pos
    exact lt_irrefl _ pos
  · rw [hx,one_pow,div_one]
  · rintro _ ⟨Z,hz,hn,rfl⟩
    exact (div_le_iff₀ (by rw [frob_sq]; exact energy_pos hn)).mpr (cap Z hz)


/- Projection form of the inequality and the classification. -/
omit [DecidableEq b] in
theorem projection_bound (E : Submodule ℂ (H (a × b))) (hdim : 2 ≤ finrank ℂ E) :
    3 ≤ ((Fintype.card a : ℝ) + Fintype.card b) * sOne E := by
  classical
  exact (maxima E hdim).2.2.2.2

variable [DecidableEq a]

open scoped Classical in
theorem projection_equality (E : Submodule ℂ (H (a × b))) (hdim : finrank ℂ E = 2) :
    ((Fintype.card a : ℝ) + Fintype.card b) * sOne E = 3 ↔
    ∃ (X Y : Matrix a b ℂ) (q : a → Prop) (u : b → Prop)
      (L : Matrix a (Subtype q) ℂ) (R : Matrix b (Subtype u) ℂ),
      Blocks X Y L R ∧ (∀ Z, vec Z ∈ E ↔ ∃ z w : ℂ, Z = z • X + w • Y) := by
  obtain ⟨_,_,rat,cap,bd⟩ := maxima E hdim.ge
  constructor
  · intro eq
    obtain ⟨X,Y,q,u,L,R,h,hs⟩ := normal_form (matrices E) (by rwa [dimension]) cap eq
    exact ⟨X,Y,q,u,L,R,h,fun Z => mem_matrices.symm.trans (hs Z)⟩
  · rintro ⟨X,Y,q,u,L,R,h,hs⟩
    obtain ⟨Z,hz,hn,e⟩ := rat.1
    obtain ⟨z,w,rfl⟩ := (hs Z).mp (mem_matrices.mp hz)
    apply le_antisymm _ bd
    rw [e,← mul_div_assoc]
    exact (div_le_iff₀ (by rw [frob_sq]; exact energy_pos hn)).mpr (h.bound z w)

variable {k : Type} [Fintype k]

def productSpan (u : k → H a) (v : k → H b) :=
  Submodule.span ℂ (Set.range fun i => pureVec (u i) (v i))

omit [DecidableEq a] [DecidableEq b] [Fintype k] in
theorem transfer_span (E : Submodule ℂ (H (a × b))) (u : k → H a) (v : k → H b)
    (h : E ≤ productSpan u v) :
    matrices E ≤ StageC.products (fun i j => u i j) (fun i j => bar (v i) j) := by
  let T := StageC.products (fun i j => u i j) (fun i j => bar (v i) j)
  have incl : productSpan u v ≤ T.comap vec.symm.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change vec.symm (pureVec (u i) (v i)) ∈ T
    have e : vec.symm (pureVec (u i) (v i)) =
        vecMulVec (fun j => u i j) (star fun j => bar (v i) j) := by
      ext l j
      change pureVec (u i) (v i) (l,j) = _
      simp [pure_apply,vecMulVec_apply,bar_apply,Complex.star_def]
    rw [e]
    exact Submodule.subset_span ⟨i,rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  exact incl (h hx)

omit [DecidableEq a] [DecidableEq b] in
theorem projection_sector (E : Submodule ℂ (H (a × b))) (hdim : 2 ≤ finrank ℂ E)
    (u : k → H a) (v : k → H b) (h : E ≤ productSpan u v) :
    3 < 2 * ((Fintype.card k : ℝ) - finrank ℂ E + 2) * sOne E := by
  classical
  have g := StageC.sector (matrices E) (by rwa [dimension]) _ _ (transfer_span E u v h)
    (maxima E hdim).2.2.2.1
  rwa [dimension] at g

omit [DecidableEq a] [DecidableEq b] in
theorem projection_product_span (E : Submodule ℂ (H (a × b))) (hdim : 2 ≤ finrank ℂ E)
    (u : k → H a) (v : k → H b) (h : E ≤ productSpan u v) :
    3 < 2 * (Fintype.card k : ℝ) * sOne E := by
  classical
  exact StageC.product_span (matrices E) (by rwa [dimension]) _ _ (transfer_span E u v h)
    (maxima E hdim).2.2.2.1

#print axioms Pencil.StageD.pure_ip
#print axioms Pencil.StageD.pure_outer
#print axioms Pencil.StageD.maxima
#print axioms Pencil.StageD.projection_bound
#print axioms Pencil.StageD.projection_equality
#print axioms Pencil.StageD.projection_product_span
#print axioms Pencil.StageD.projection_sector


omit [DecidableEq a] [DecidableEq b] in
theorem pure_norm (u : H a) (v : H b) : ‖pureVec u v‖ = ‖u‖ * ‖v‖ := by
  have e := pure_ip u u v v
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at e
  have he : ‖pureVec u v‖^2 = (‖u‖ * ‖v‖)^2 := by
    apply ofReal_injective
    rw [ofReal_pow,ofReal_pow,ofReal_mul,mul_pow]
    exact e
  nlinarith [norm_nonneg (pureVec u v),mul_nonneg (norm_nonneg u) (norm_nonneg v)]

omit [DecidableEq a] [DecidableEq b] in
theorem unit_iff (x : H (a × b)) :
    UnitProduct x ↔ ‖x‖ = 1 ∧ ∃ (u : H a) (v : H b), x = tensorCoords (u ⊗ₜ[ℂ] v) := by
  constructor
  · rintro ⟨u,v,hu,hv,rfl⟩
    exact ⟨by rw [pure_norm,hu,hv,mul_one],u,v,rfl⟩
  rintro ⟨h,u,v,rfl⟩
  change ‖pureVec u v‖ = 1 at h
  rw [pure_norm] at h
  have hn : ‖u‖ ≠ 0 := by intro e; rw [e,zero_mul] at h; exact zero_ne_one h
  refine ⟨(‖u‖:ℂ)⁻¹ • u, (‖u‖:ℂ) • v, ?_, ?_, ?_⟩
  · rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      _root_.abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ hn]
  · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,_root_.abs_of_nonneg (norm_nonneg _),h]
  · change pureVec u v = _
    ext ⟨i,j⟩
    rw [pure_apply,pure_apply]
    change u i*v j = ((‖u‖:ℂ)⁻¹*u i)*((‖u‖:ℂ)*v j)
    rw [mul_mul_mul_comm,inv_mul_cancel₀ (ofReal_ne_zero.mpr hn),one_mul]

omit [DecidableEq a] in
theorem square_projection_strict (E : Submodule ℂ (H (a × a))) (hdim : 2 ≤ finrank ℂ E)
    (hn : ¬ 3 ∣ Fintype.card a) : 3 < 2*(Fintype.card a : ℝ)*sOne E := by
  classical
  have bd := projection_bound E hdim
  rw [← two_mul] at bd
  exact bd.lt_of_ne (fun he => hn (square_dvd (matrices E) (by rwa [dimension]) _
    (maxima E hdim).2.2.2.1 he.symm))

#print axioms Pencil.StageD.unit_iff
#print axioms Pencil.StageD.square_projection_strict

end Pencil.StageD

