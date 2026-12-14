import Bridges
noncomputable section
namespace Pencil.Reduction
open Finset Pencil.Physical Pencil.StageD Pencil.Bridges FiniteDimensional
open scoped Matrix ComplexConjugate InnerProductSpace ComplexOrder TensorProduct
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
variable {a b k i j c d : Type} [Fintype a] [Fintype b] [Fintype k] [Fintype i] [Fintype j]
  [Fintype c] [Fintype d] {M : ℕ}

def pad (e : i ↪ j) {V : Type} [Zero V] (x : i → V) : j → V :=
  Function.extend e x 0

theorem pad_on (e : i ↪ j) {V : Type} [Zero V] (x : i → V) (l : i) :
    pad e x (e l) = x l := e.injective.extend_apply x 0 l

theorem pad_off (e : i ↪ j) {V : Type} [Zero V] (x : i → V) (l : j)
    (h : l ∉ Set.range e) : pad e x l = 0 := by
  classical
  simp [pad,Function.extend, show ¬ ∃ m, e m = l from h]

def widen (e : i ↪ j) : H i →ₗ[ℂ] H j where
  toFun x := (WithLp.equiv 2 _).symm (pad e (fun l => x l))
  map_add' x y := by
    ext l
    change pad e (fun t => (x+y) t) l = pad e (fun t => x t) l + pad e (fun t => y t) l
    by_cases h : l ∈ Set.range e
    · obtain ⟨m,rfl⟩ := h
      simp [pad_on]
    rw [pad_off _ _ _ h,pad_off _ _ _ h,pad_off _ _ _ h,zero_add]
  map_smul' r x := by
    ext l
    change pad e (fun t => (r • x) t) l = r • pad e (fun t => x t) l
    by_cases h : l ∈ Set.range e
    · obtain ⟨m,rfl⟩ := h
      simp [pad_on]
    rw [pad_off _ _ _ h,pad_off _ _ _ h,smul_zero]

theorem widen_ip (e : i ↪ j) (x y : H i) :
    inner (widen e x) (widen e y) = (inner x y : ℂ) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct,Matrix.dotProduct,Pi.star_apply]
  symm
  apply Fintype.sum_of_injective e e.injective
  · intro l h
    change _ * pad e (fun t => y t) l = 0
    rw [pad_off _ _ _ h,mul_zero]
  · intro l
    change _ = star (pad e (fun t => x t) (e l)) * pad e (fun t => y t) (e l)
    rw [pad_on,pad_on]
    rfl

def Local (S : Submodule ℂ (H a)) (V : H a →ₗ[ℂ] H c) :=
  ∀ x ∈ S, ∀ y ∈ S, inner (V x) (V y) = (inner x y : ℂ)

theorem represent {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (h : finrank ℂ E ≤ M) : ∃ f : E →ₗ[ℂ] H (Fin M), ∀ x y, inner (f x) (f y) = (inner x y : ℂ) := by
  let B := stdOrthonormalBasis ℂ E
  let e := Fin.castLEEmb h
  refine ⟨(widen e).comp B.repr.toLinearEquiv.toLinearMap,fun x y => ?_⟩
  exact (widen_ip e (B.repr x) (B.repr y)).trans (B.repr.inner_map_map x y)

theorem extend_subspace {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (S : Submodule ℂ E) (h : finrank ℂ S ≤ M) :
    ∃ V : E →ₗ[ℂ] H (Fin M), ∀ x ∈ S, ∀ y ∈ S, inner (V x) (V y) = (inner x y : ℂ) := by
  obtain ⟨f,hf⟩ := represent (E := ↥S) (M := M) h
  refine ⟨f.comp (orthogonalProjection S).toLinearMap,?_⟩
  intro x hx y hy
  change inner (f (orthogonalProjection S x)) (f (orthogonalProjection S y)) = _
  have ex : orthogonalProjection S x = (⟨x,hx⟩ : S) :=
    orthogonalProjection_mem_subspace_eq_self (⟨x,hx⟩ : S)
  have ey : orthogonalProjection S y = (⟨y,hy⟩ : S) :=
    orthogonalProjection_mem_subspace_eq_self (⟨y,hy⟩ : S)
  rw [ex,ey,hf,Submodule.coe_inner]

theorem local_exists (S : Submodule ℂ (H a)) (h : finrank ℂ S ≤ M) :
    ∃ V : H a →ₗ[ℂ] H (Fin M), Local S V := extend_subspace S h

def both (U : H a →ₗ[ℂ] H c) (V : H b →ₗ[ℂ] H d) : AB a b →ₗ[ℂ] AB c d :=
  tensorCoords.toLinearMap.comp ((TensorProduct.map U V).comp tensorCoords.symm.toLinearMap)

theorem both_pure (U : H a →ₗ[ℂ] H c) (V : H b →ₗ[ℂ] H d) (u : H a) (v : H b) :
    both U V (pureVec u v) = pureVec (U u) (V v) := by
  simp [both,pureVec,TensorProduct.map_tmul]

theorem both_ip (u : i → H a) (v : i → H b)
    {U : H a →ₗ[ℂ] H c} {V : H b →ₗ[ℂ] H d}
    (hu : Local (Submodule.span ℂ (Set.range u)) U)
    (hv : Local (Submodule.span ℂ (Set.range v)) V) :
    Local (productSpan u v) (both U V) := by
  have g (l) (y) (hy : y ∈ productSpan u v) :
      inner (both U V (pureVec (u l) (v l))) (both U V y) =
      (inner (pureVec (u l) (v l)) y : ℂ) := by
    unfold productSpan at hy
    refine Submodule.span_induction hy ?_ ?_ ?_ ?_
    · intro z hz
      obtain ⟨m,rfl⟩ := hz
      rw [both_pure,both_pure,pure_ip,pure_ip,
        hu _ (Submodule.subset_span ⟨l,rfl⟩) _ (Submodule.subset_span ⟨m,rfl⟩),
        hv _ (Submodule.subset_span ⟨l,rfl⟩) _ (Submodule.subset_span ⟨m,rfl⟩)]
    · simp
    · intro x y hx hy; rw [map_add,inner_add_right,hx,hy,inner_add_right]
    · intro t x hx; rw [map_smul,inner_smul_right,hx,inner_smul_right]
  intro x hx y hy
  unfold productSpan at hx
  refine Submodule.span_induction hx ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨l,rfl⟩ := hz
    exact g l y hy
  · simp
  · intro x z hx hz; rw [map_add,inner_add_left,hx,hz,inner_add_left]
  · intro t x hx; rw [map_smul,inner_smul_left,hx,inner_smul_left]

theorem compress (x : k → AB a b) (u : i → H a) (v : i → H b)
    (sep : residual x = residual (fun l => pureVec (u l) (v l)))
    (rank : finrank ℂ (supp x) ≤ M) :
    ∃ (S : Submodule ℂ (H a)) (T : Submodule ℂ (H b))
      (U : H a →ₗ[ℂ] H (Fin M)) (V : H b →ₗ[ℂ] H (Fin M)),
      Local S U ∧ Local T V ∧ Local (supp x) (both U V) ∧
      (∀ w ∈ supp x, w ∈ Submodule.span ℂ {z | ∃ f ∈ S, ∃ g ∈ T, pureVec f g = z}) ∧
      gram (fun l => both U V (x l)) = gram x := by
  obtain ⟨s,hs,f,g,he,_,hc⟩ := product_basis x u v (sep_form _ _ sep)
  obtain ⟨U,hu⟩ := local_exists _ ((finrank_range_le_card (R := ℂ) f).trans (hc.le.trans rank))
  obtain ⟨V,hv⟩ := local_exists _ ((finrank_range_le_card (R := ℂ) g).trans (hc.le.trans rank))
  have iso : Local (supp x) (both U V) := he.symm ▸ both_ip f g hu hv
  refine ⟨_,_,U,V,hu,hv,iso,?_,?_⟩
  · rw [he]
    apply Submodule.span_le.mpr
    rintro z ⟨l,rfl⟩
    exact Submodule.subset_span ⟨f l,Submodule.subset_span ⟨l,rfl⟩,
      g l,Submodule.subset_span ⟨l,rfl⟩,rfl⟩
  · ext l m
    rw [gram_entry,gram_entry]
    exact iso _ (Submodule.subset_span ⟨m,rfl⟩) _ (Submodule.subset_span ⟨l,rfl⟩)

theorem transport (x : i → AB a b) (y : j → AB a b)
    (h : residual x = residual y) (W : AB a b →ₗ[ℂ] AB c d) :
    residual (fun l => W (x l)) = residual (fun l => W (y l)) := by
  classical
  ext z w
  let v := LinearMap.adjoint W (EuclideanSpace.single z 1)
  let u := LinearMap.adjoint W (EuclideanSpace.single w 1)
  have he := (bilinear x v u).symm.trans ((congrArg (fun A => (star (fun l => v l)) ⬝ᵥ (A *ᵥ (fun l => u l))) h).trans (bilinear y v u))
  simp only [v,u,LinearMap.adjoint_inner_left,LinearMap.adjoint_inner_right,
    EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right,
    map_one,one_mul,mul_one,Complex.star_def] at he
  exact he

def state (x : Bool × k → AB a b) :=
  right (pure (fun z : k × Bool × (a × b) => x (z.2.1,z.1) z.2.2))

theorem state_residual (x : Bool × k → AB a b) :
    right (state x) = residual x := successive_trace x

theorem state_qubit (x : Bool × k → AB a b) :
    left (state x) = left (gram x) := by
  ext z w
  simp only [state,left,right,gram,Bridges.pure,amp]
  rw [sum_comm]

theorem spectral_columns (A : Matrix (a × b) (a × b) ℂ) (h : A.PosSemidef) :
    ∃ x : a × b → AB a b, residual x = A ∧
      ∀ l m, l ≠ m → (inner (x m) (x l) : ℂ) = 0 := by
  classical
  let B := h.1.eigenvectorBasis
  let t := h.1.eigenvalues
  let x := fun l => (Real.sqrt (t l) : ℂ) • B l
  refine ⟨x,?_,?_⟩
  · ext z w
    have e : A = h.1.eigenvectorUnitary.val * Matrix.diagonal (fun l => (t l : ℂ)) * h.1.eigenvectorUnitary.valᴴ := h.1.spectral_theorem
    conv_rhs => rw [e,Matrix.mul_apply]
    apply sum_congr rfl
    intro l _
    rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply,Complex.star_def]
    simp only [Bridges.pure,amp,x,B,PiLp.smul_apply,smul_eq_mul,map_mul,Complex.conj_ofReal,
      Matrix.IsHermitian.eigenvectorUnitary_apply]
    have ht : (Real.sqrt (t l) : ℂ)^2 = (t l : ℂ) := by
      rw [← Complex.ofReal_pow,Real.sq_sqrt (h.eigenvalues_nonneg l)]
    dsimp only [t] at *
    change _ = h.1.eigenvectorBasis l z * (h.1.eigenvalues l : ℂ) * conj (h.1.eigenvectorBasis l w)
    linear_combination h.1.eigenvectorBasis l z * conj (h.1.eigenvectorBasis l w) * ht
  · intro l m hne
    dsimp only [x]
    rw [inner_smul_left,inner_smul_right,orthonormal_iff_ite.mp B.orthonormal,if_neg hne.symm,mul_zero,mul_zero]

theorem diagonal_purifier [DecidableEq a] [DecidableEq b] (A : Matrix (Bool × (a × b)) (Bool × (a × b)) ℂ)
    (h : A.PosSemidef) :
    ∃ x : Bool × (Bool × (a × b)) → AB a b, state x = A ∧
      right (gram x) = Matrix.diagonal (fun l => right (gram x) l l) := by
  classical
  obtain ⟨z,hz,ho⟩ := spectral_columns A h
  let x := fun l : Bool × (Bool × (a × b)) =>
    (WithLp.equiv 2 _).symm (fun j => z l.2 (l.1,j))
  refine ⟨x,hz,?_⟩
  ext l m
  by_cases e : l = m
  · subst m
    rw [Matrix.diagonal_apply_eq]
  rw [Matrix.diagonal_apply_ne _ e]
  have hi := ho l m e
  rw [EuclideanSpace.inner_eq_star_dotProduct,Matrix.dotProduct,Fintype.sum_prod_type] at hi
  simp only [right,gram_entry,EuclideanSpace.inner_eq_star_dotProduct,Matrix.dotProduct]
  exact hi

theorem padded_residual (x : i → AB a b) (e : i ↪ j) :
    residual (pad e x) = residual x := by
  ext z w
  symm
  simp only [Bridges.residual,right,Bridges.pure,amp]
  apply Fintype.sum_of_injective e e.injective
  · intro l h
    simp [pad_off e x l h]
  · intro l
    rw [pad_on]

theorem rank_columns (x : k → AB a b) (rank : finrank ℂ (supp x) ≤ M) :
    ∃ y : Fin M → AB a b, residual y = residual x := by
  classical
  obtain ⟨z,hz,ho⟩ := spectral_columns _ (residual_psd x)
  let J := {l // z l ≠ 0}
  let y := fun l : J => z l.val
  have he : residual y = residual z := by
    ext v w
    simp only [Bridges.residual,right,Bridges.pure,amp]
    apply Fintype.sum_of_injective (fun m : J => m.val) Subtype.val_injective
    · intro l h
      have hl : z l = 0 := by
        by_contra hn
        exact h ⟨⟨l,hn⟩,rfl⟩
      simp [hl]
    · intro l; rfl
  have li : LinearIndependent ℂ y := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg l
    have e := congrArg (fun w => (inner (y l) w : ℂ)) hg
    dsimp only at e
    rw [inner_sum,inner_zero_right,sum_eq_single l] at e
    · rw [inner_smul_right] at e
      exact (mul_eq_zero.mp e).resolve_right (inner_self_ne_zero.mpr l.property)
    · intro m _ hn
      rw [inner_smul_right,ho _ _ (fun h => hn (Subtype.ext h)),mul_zero]
    · simp
  have hc : Fintype.card J ≤ M := by
    rw [equal_support x y (sep_form _ _ (he.trans hz).symm)] at rank
    simpa [supp,finrank_span_eq_card li] using rank
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card J ≤ Fintype.card (Fin M) by simpa using hc)
  exact ⟨_,(padded_residual y e).trans (he.trans hz)⟩

def outer (u v : AB a b) : Matrix (a × b) (a × b) ℂ :=
  fun l m => u l * conj (v m)

theorem outer_span (y : i → AB a b) (u v : AB a b) (hu : u ∈ supp y) (hv : v ∈ supp y) :
    outer u v ∈ Submodule.span ℂ (Set.range (fun j : i × i => outer (y j.1) (y j.2))) := by
  let S := Submodule.span ℂ (Set.range (fun j : i × i => outer (y j.1) (y j.2)))
  have g (l) : outer (y l) v ∈ S := by
    unfold supp at hv
    refine Submodule.span_induction hv ?_ ?_ ?_ ?_
    · intro w hw
      obtain ⟨m,rfl⟩ := hw
      exact Submodule.subset_span ⟨(l,m),rfl⟩
    ·
      rw [show outer (y l) 0 = 0 by ext; simp [outer]]
      exact S.zero_mem
    · intro z w hz hw
      rw [show outer (y l) (z+w) = outer (y l) z + outer (y l) w by ext; simp [outer,mul_add]]
      exact S.add_mem hz hw
    · intro t z hz
      rw [show outer (y l) (t • z) = conj t • outer (y l) z by ext; simp [outer,mul_left_comm]]
      exact S.smul_mem _ hz
  unfold supp at hu
  refine Submodule.span_induction hu ?_ ?_ ?_ ?_
  · intro w hw
    obtain ⟨l,rfl⟩ := hw
    exact g l
  ·
    rw [show outer 0 v = 0 by ext; simp [outer]]
    exact S.zero_mem
  · intro z w hz hw
    rw [show outer (z+w) v = outer z v + outer w v by ext; simp [outer,add_mul]]
    exact S.add_mem hz hw
  · intro t z hz
    rw [show outer (t • z) v = t • outer z v by ext; simp [outer,mul_assoc]]
    exact S.smul_mem _ hz

theorem dependence (x : i → AB a b) (rank : finrank ℂ (supp x) ≤ M)
    (many : M^2 < Fintype.card i) :
    ∃ r : i → ℝ, (∀ l, r l ≤ 1) ∧ (∃ l, r l = 1) ∧
      ∀ z w, ∑ l, (r l : ℂ) * outer (x l) (x l) z w = 0 := by
  classical
  obtain ⟨y,hy⟩ := rank_columns x rank
  let P := fun l => outer (x l) (x l)
  have hn : ¬ LinearIndependent ℂ P := by
    intro li
    let B := fun j : Fin M × Fin M => outer (y j.1) (y j.2)
    have h : Submodule.span ℂ (Set.range P) ≤ Submodule.span ℂ (Set.range B) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨l,rfl⟩
      have hm : x l ∈ supp y := by
        rw [equal_support y x (sep_form _ _ hy)]
        exact Submodule.subset_span ⟨l,rfl⟩
      exact outer_span y _ _ hm hm
    have hc := (Submodule.finrank_mono h).trans (finrank_range_le_card (R := ℂ) B)
    dsimp only at hc
    rw [finrank_span_eq_card li,Fintype.card_prod,Fintype.card_fin,← pow_two] at hc
    exact many.not_le hc
  obtain ⟨g,hg,l,hl⟩ := Fintype.not_linearIndependent_iff.mp hn
  let f := fun m => g m / g l
  have hf (z w) : ∑ m, f m * P m z w = 0 := by
    have e := congrArg (fun A => A z w) hg
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] at e
    simp only [f,div_mul_eq_mul_div,← sum_div,e,zero_div]
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun m => (f m).re) ⟨l,mem_univ _⟩
  have hpos : 0 < (f j).re := lt_of_lt_of_le (by simp [f,div_self hl]) (hj l (mem_univ _))
  refine ⟨fun m => (f m).re / (f j).re, fun m => (div_le_one hpos).mpr (hj m (mem_univ _)),
    ⟨j,div_self hpos.ne'⟩,?_⟩
  intro z w
  have ec := congrArg (starRingEnd ℂ) (hf w z)
  simp only [map_sum,map_mul,map_zero,P,outer,Complex.conj_conj] at ec
  have e : ∑ m, ((f m).re : ℂ) * P m z w = 0 := by
    have h (m) : ((f m).re : ℂ) = (f m + conj (f m))/2 := by
      apply Complex.ext <;> simp
    simp only [h,div_mul_eq_mul_div,← sum_div,add_mul,sum_add_distrib,hf,zero_add]
    rw [← zero_div (2 : ℂ)]
    congr 1
    simpa only [P,outer,mul_comm (conj _) (x _ _)] using ec
  simp only [Complex.ofReal_div,div_mul_eq_mul_div,← sum_div]
  exact (congrArg (fun v => v / ((f j).re : ℂ)) e).trans (zero_div _)

def Factors (x : AB a b) := ∃ u v, pureVec u v = x

theorem scale_factor {x : AB a b} (h : Factors x) (t : ℂ) : Factors (t • x) := by
  obtain ⟨u,v,rfl⟩ := h
  refine ⟨t • u,v,?_⟩
  ext ⟨l,m⟩
  simp [pure_apply,mul_assoc]

theorem shorten (x : i → AB a b) (rank : finrank ℂ (supp x) ≤ M)
    (many : M^2 < Fintype.card i) (hp : ∀ l, Factors (x l)) :
    ∃ (j : Type) (_ : Fintype j) (y : j → AB a b),
      Fintype.card j < Fintype.card i ∧ residual y = residual x ∧ ∀ l, Factors (y l) := by
  classical
  obtain ⟨r,hr,⟨l,hl⟩,he⟩ := dependence x rank many
  let y := fun m => (Real.sqrt (1-r m) : ℂ) • x m
  have hy : residual y = residual x := by
    ext z w
    have e (m) : y m z * conj (y m w) = x m z * conj (x m w) -
        (r m : ℂ) * outer (x m) (x m) z w := by
      have ht : (Real.sqrt (1-r m) : ℂ)^2 = 1 - (r m : ℂ) := by
        rw [← Complex.ofReal_pow,Real.sq_sqrt (sub_nonneg.mpr (hr m)),Complex.ofReal_sub,Complex.ofReal_one]
      simp only [y,PiLp.smul_apply,smul_eq_mul,map_mul,Complex.conj_ofReal,outer]
      linear_combination x m z * conj (x m w) * ht
    simp only [Bridges.residual,right,Bridges.pure,amp,e,sum_sub_distrib,he,sub_zero]
  let J := {m // m ≠ l}
  refine ⟨J,inferInstance,fun m => y m.val,?_,?_,fun m => scale_factor (hp _) _⟩
  · exact Fintype.card_lt_of_injective_not_surjective (fun m : J => m.val)
      Subtype.val_injective (fun hs => by obtain ⟨m,hm⟩ := hs l; exact m.property hm)
  · rw [← hy]
    ext z w
    simp only [Bridges.residual,right,Bridges.pure,amp]
    apply Fintype.sum_of_injective (fun m : J => m.val) Subtype.val_injective
    · intro m h
      by_cases hm : m = l
      · simp [y,hm,hl]
      exact (h ⟨⟨m,hm⟩,rfl⟩).elim
    · intro m; rfl

theorem length_bound (x : i → AB a b) (rank : finrank ℂ (supp x) ≤ M)
    (hp : ∀ l, Factors (x l)) :
    ∃ y : Fin (M^2) → AB a b, residual y = residual x ∧ ∀ l, Factors (y l) := by
  classical
  let P := fun n : ℕ => ∃ (j : Type) (_ : Fintype j) (z : j → AB a b),
    Fintype.card j = n ∧ residual z = residual x ∧ ∀ l, Factors (z l)
  have ex : ∃ n, P n := ⟨_,i,inferInstance,x,rfl,rfl,hp⟩
  obtain ⟨j,hj,z,hc,hz,hp'⟩ := Nat.find_spec ex
  have bound : Fintype.card j ≤ M^2 := by
    by_contra! h
    rw [equal_support x z (sep_form _ _ hz.symm)] at rank
    obtain ⟨k,hk,y,hy,he,hf⟩ := shorten z rank h hp'
    exact (Nat.find_min ex (hy.trans_eq hc)) ⟨k,hk,y,rfl,he.trans hz,hf⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card j ≤ Fintype.card (Fin (M^2)) by simpa using bound)
  refine ⟨pad e z,(padded_residual z e).trans hz,?_⟩
  intro l
  by_cases h : l ∈ Set.range e
  · obtain ⟨m,rfl⟩ := h
    rw [pad_on]
    exact hp' m
  rw [pad_off _ _ _ h]
  refine ⟨0,0,?_⟩
  ext ⟨s,t⟩
  simp [pure_apply]

theorem bounded_factor {x : AB a b} (hp : Factors x) (h : ‖x‖ ≤ 1) :
    ∃ u v, pureVec u v = x ∧ ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 := by
  obtain ⟨u,v,rfl⟩ := hp
  rw [pure_norm] at h
  by_cases hn : ‖u‖ = 0
  · have hu := norm_eq_zero.mp hn
    subst u
    refine ⟨0,0,?_,by simp,by simp⟩
    ext ⟨l,m⟩
    simp [pure_apply]
  refine ⟨(‖u‖:ℂ)⁻¹ • u, (‖u‖:ℂ) • v, ?_, ?_, ?_⟩
  · ext ⟨l,m⟩
    rw [pure_apply,pure_apply]
    change ((‖u‖:ℂ)⁻¹*u l)*((‖u‖:ℂ)*v m) = u l*v m
    rw [mul_mul_mul_comm,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hn),one_mul]
  · rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ hn]
  · rwa [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]

theorem col_bound (x : i → AB a b) (ht : (residual x).trace = 1) (l : i) :
    ‖x l‖ ≤ 1 := by
  rw [residual_trace,Complex.ofReal_eq_one] at ht
  have h := (single_le_sum (f := fun m => ‖x m‖^2)
    (fun m _ => sq_nonneg _) (mem_univ l)).trans ht.le
  nlinarith

theorem model_of_columns [DecidableEq k] (x : Bool × k → AB a b) {p : ℝ}
    (hq : left (gram x) = Matrix.diagonal (fun q => (prob p q : ℂ)))
    (hc : right (gram x) = Matrix.diagonal (fun l => right (gram x) l l))
    (hr : finrank ℂ (supp x) ≤ M)
    (u : i → H a) (v : i → H b)
    (sep : residual x = residual (fun l => pureVec (u l) (v l))) :
    x ∈ model a b k M (M^2) p := by
  classical
  have ht : (residual x).trace = 1 := by
    have e : (residual x).trace = (left (gram x)).trace := by
      simp only [Matrix.trace,Matrix.diag_apply,Bridges.residual,right,left,gram]
      rw [sum_comm,Fintype.sum_prod_type]
    rw [e,hq,Matrix.trace_diagonal]
    simp [prob]
  obtain ⟨y,hy⟩ := rank_columns x hr
  let z := fun l => pureVec (u l) (v l)
  have hz : finrank ℂ (supp z) ≤ M := by
    rw [equal_support z x (sep_form _ _ sep.symm)]
    exact hr
  obtain ⟨w,hw,hf⟩ := length_bound z hz (fun l => ⟨u l,v l,rfl⟩)
  have hwe := hw.trans sep.symm
  choose f g he hb hg using fun l => bounded_factor (hf l) (col_bound w (by rw [hwe,ht]) l)
  refine ⟨⟨⟨⟨?_,hq⟩,hc⟩,y,?_,hy⟩,(f,g),?_,?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (col_bound x ht)
  · rw [Metric.mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (col_bound y (by rw [hy,ht]))
  · rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
    exact max_le ((pi_norm_le_iff_of_nonneg zero_le_one).mpr hb)
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr hg)
  · simp only [products,he]
    exact hwe

theorem rank_eq (x : k → AB a b) : (residual x).rank = finrank ℂ (supp x) := by
  classical
  let A : Matrix (a × b) k ℂ := fun z l => x l z
  have he : residual x = A * Aᴴ := by
    ext z w
    simp [Bridges.residual,right,Bridges.pure,amp,A,Matrix.mul_apply,Complex.star_def]
  rw [he,Matrix.rank_self_mul_conjTranspose,Matrix.rank_eq_finrank_span_cols]
  let E : AB a b ≃ₗ[ℂ] ((a × b) → ℂ) := WithLp.linearEquiv 2 ℂ _
  have h := LinearEquiv.finrank_map_eq E (supp x)
  rw [supp,Submodule.map_span,← Set.range_comp] at h
  exact h

theorem state_psd (x : Bool × k → AB a b) : (state x).PosSemidef := by
  let z : k → AB Bool (a × b) :=
    fun l => (WithLp.equiv 2 _).symm (fun j => x (j.1,l) j.2)
  exact residual_psd z

abbrev Env (M : ℕ) := Bool × (Fin M × Fin M)
abbrev Fixed (M : ℕ) := Bool × Env M → AB (Fin M) (Fin M)

theorem reduce_columns (x : Bool × k → AB a b) {p : ℝ}
    (hq : left (gram x) = Matrix.diagonal (fun q => (prob p q : ℂ)))
    (hr : finrank ℂ (supp x) ≤ M)
    (u : i → H a) (v : i → H b)
    (sep : residual x = residual (fun l => pureVec (u l) (v l))) :
    ∃ (S : Submodule ℂ (H a)) (T : Submodule ℂ (H b))
      (U : H a →ₗ[ℂ] H (Fin M)) (V : H b →ₗ[ℂ] H (Fin M)) (y : Fixed M),
      Local S U ∧ Local T V ∧ Local (supp x) (both U V) ∧
      (∀ w ∈ supp x, w ∈ Submodule.span ℂ {z | ∃ f ∈ S, ∃ g ∈ T, pureVec f g = z}) ∧
      state y = state (fun l => both U V (x l)) ∧
      y ∈ model (Fin M) (Fin M) (Env M) M (M^2) p := by
  obtain ⟨S,T,U,V,hu,hv,hi,hs,hg⟩ := compress x u v sep hr
  let W := both U V
  let z := fun l => W (x l)
  obtain ⟨y,hy,hc⟩ := diagonal_purifier _ (state_psd z)
  refine ⟨S,T,U,V,y,hu,hv,hi,hs,hy,?_⟩
  have eq : residual y = residual z := by rw [← state_residual,hy,state_residual]
  apply model_of_columns y _ hc _ (fun l => U (u l)) (fun l => V (v l))
  · rw [eq]
    simpa only [z,W,both_pure] using transport _ _ sep (both U V)
  · rw [← state_qubit,hy,state_qubit]
    exact (congrArg left hg).trans hq
  · rw [equal_support y z (sep_form _ _ eq)]
    have he : supp z = (supp x).map W := by
      rw [supp,supp,Submodule.map_span,← Set.range_comp]
      rfl
    rw [he]
    exact (Submodule.finrank_map_le _ _).trans hr

abbrev QB := OrthonormalBasis Bool ℂ (H Bool)

def fiber (x : Bool × k → AB a b) (l : k) (s : a × b) : H Bool :=
  (WithLp.equiv 2 _).symm (fun q => x (q,l) s)

def rotate (B : QB) (x : Bool × k → AB a b) : Bool × k → AB a b :=
  fun l => (WithLp.equiv 2 _).symm (fun s => B.repr (fiber x l.2 s) l.1)

theorem rotate_residual (B : QB) (x : Bool × k → AB a b) :
    residual (rotate B x) = residual x := by
  ext s t
  simp only [Bridges.residual,right,Bridges.pure,amp,Fintype.sum_prod_type]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro l _
  have e := B.repr.inner_map_map (fiber x l t) (fiber x l s)
  simp only [EuclideanSpace.inner_eq_star_dotProduct,Matrix.dotProduct,Pi.star_apply,
    Complex.star_def,mul_comm (conj _) _] at e
  exact e

def HasSpectrum (A : Matrix Bool Bool ℂ) (p : ℝ) (B : QB) :=
  ∀ q, A *ᵥ (fun l => B q l) = (prob p q : ℂ) • (fun l => B q l)

theorem rotate_qubit (B : QB) (x : Bool × k → AB a b) {p : ℝ}
    (h : HasSpectrum (left (state x)) p B) :
    left (gram (rotate B x)) = Matrix.diagonal (fun q => (prob p q : ℂ)) := by
  ext q r
  have he : (star (fun l => B q l)) ⬝ᵥ (left (state x) *ᵥ (fun l => B r l)) =
      Matrix.diagonal (fun q => (prob p q : ℂ)) q r := by
    rw [h r,Matrix.dotProduct_smul]
    change (prob p r : ℂ) * (inner (B q) (B r) : ℂ) = _
    rw [orthonormal_iff_ite.mp B.orthonormal]
    by_cases hr : q = r
    · subst r; simp
    simp [hr,Matrix.diagonal_apply_ne _ hr]
  rw [← he]
  simp only [left,gram,Bridges.pure,amp,rotate,
    OrthonormalBasis.repr_apply_apply,EuclideanSpace.inner_eq_star_dotProduct,
    Matrix.dotProduct,Matrix.mulVec,Pi.star_apply,Complex.star_def,state,right,fiber]
  simp [Fintype.sum_bool,mul_sum,sum_mul,Complex.conj_conj]
  rw [sum_comm]
  simp only [← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  refine sum_congr rfl fun l _ => ?_
  ring

theorem reduction (A : Matrix (Bool × (a × b)) (Bool × (a × b)) ℂ)
    (pos : A.PosSemidef) {p : ℝ} (B : QB) (spec : HasSpectrum (left A) p B)
    (hr : (right A).rank ≤ M) (u : i → H a) (v : i → H b)
    (sep : right A = residual (fun l => pureVec (u l) (v l))) :
    ∃ (x : Bool × (Bool × (a × b)) → AB a b)
      (S : Submodule ℂ (H a)) (T : Submodule ℂ (H b))
      (U : H a →ₗ[ℂ] H (Fin M)) (V : H b →ₗ[ℂ] H (Fin M)) (y : Fixed M),
      state x = A ∧ Local S U ∧ Local T V ∧ Local (supp (rotate B x)) (both U V) ∧
      (∀ w ∈ supp (rotate B x), w ∈ Submodule.span ℂ {z | ∃ f ∈ S, ∃ g ∈ T, pureVec f g = z}) ∧
      state y = state (fun l => both U V (rotate B x l)) ∧
      y ∈ model (Fin M) (Fin M) (Env M) M (M^2) p := by
  classical
  obtain ⟨x,hx,_⟩ := diagonal_purifier A pos
  have he : residual (rotate B x) = right A := by
    rw [rotate_residual,← state_residual,hx]
  have hq := rotate_qubit B x (p := p) (by rwa [hx])
  have rank : finrank ℂ (supp (rotate B x)) ≤ M := by rwa [← rank_eq,he]
  obtain ⟨S,T,U,V,y,h⟩ := reduce_columns _ hq rank u v (he.trans sep)
  exact ⟨x,S,T,U,V,y,hx,h⟩

/-- The order argument for any operational rate defined by block outputs.
The admissible maps may change with block length. -/
def achievable {X Y : ℕ → Type} (P : ∀ n, Set (X n → Y n)) (x : ∀ n, X n)
    (test : (∀ n, Y n) → ℝ → Prop) : Set ℝ :=
  {r | ∃ f : ∀ n, X n → Y n, (∀ n, f n ∈ P n) ∧ test (fun n => f n (x n)) r}

theorem prepend {X Z Y : ℕ → Type} (P : ∀ n, Set (X n → Y n))
    (Q : ∀ n, Set (Z n → Y n)) (x : ∀ n, X n) (z : ∀ n, Z n)
    (test : (∀ n, Y n) → ℝ → Prop) (T : ∀ n, Z n → X n)
    (eq : ∀ n, T n (z n) = x n) (comp : ∀ n, ∀ f ∈ P n, f ∘ T n ∈ Q n) :
    achievable P x test ⊆ achievable Q z test := by
  rintro r ⟨f,hf,hr⟩
  refine ⟨fun n => f n ∘ T n,fun n => comp n _ (hf n),?_⟩
  simpa only [Function.comp_apply,eq] using hr

theorem rate_invariant {X Z Y : ℕ → Type} (P : ∀ n, Set (X n → Y n))
    (Q : ∀ n, Set (Z n → Y n)) (x : ∀ n, X n) (z : ∀ n, Z n)
    (test : (∀ n, Y n) → ℝ → Prop) (T : ∀ n, Z n → X n) (U : ∀ n, X n → Z n)
    (eq : ∀ n, T n (z n) = x n) (back : ∀ n, U n (x n) = z n)
    (comp : ∀ n, ∀ f ∈ P n, f ∘ T n ∈ Q n) (rev : ∀ n, ∀ f ∈ Q n, f ∘ U n ∈ P n) :
    sSup (achievable P x test) = sSup (achievable Q z test) :=
  congrArg sSup (Set.Subset.antisymm (prepend P Q x z test T eq comp)
    (prepend Q P z x test U back rev))

theorem basis_choice {A : Matrix Bool Bool ℂ} (h : A.IsHermitian) (p : ℝ)
    (order : Bool ≃ Bool) (spec : ∀ q, h.eigenvalues (order q) = prob p q) :
    ∃ B, HasSpectrum A p B := by
  refine ⟨h.eigenvectorBasis.reindex order.symm,?_⟩
  intro q
  simp only [OrthonormalBasis.reindex_apply,Equiv.symm_symm,← spec]
  have e := h.mulVec_eigenvectorBasis (order q)
  ext z
  exact (congrFun e z).trans Complex.real_smul
end Pencil.Reduction
#print axioms Pencil.Reduction.pad_on
#print axioms Pencil.Reduction.pad_off
#print axioms Pencil.Reduction.widen_ip
#print axioms Pencil.Reduction.represent
#print axioms Pencil.Reduction.extend_subspace
#print axioms Pencil.Reduction.local_exists
#print axioms Pencil.Reduction.both_pure
#print axioms Pencil.Reduction.both_ip
#print axioms Pencil.Reduction.compress
#print axioms Pencil.Reduction.transport
#print axioms Pencil.Reduction.state_residual
#print axioms Pencil.Reduction.state_qubit
#print axioms Pencil.Reduction.spectral_columns
#print axioms Pencil.Reduction.diagonal_purifier
#print axioms Pencil.Reduction.padded_residual
#print axioms Pencil.Reduction.rank_columns
#print axioms Pencil.Reduction.outer_span
#print axioms Pencil.Reduction.dependence
#print axioms Pencil.Reduction.scale_factor
#print axioms Pencil.Reduction.shorten
#print axioms Pencil.Reduction.length_bound
#print axioms Pencil.Reduction.bounded_factor
#print axioms Pencil.Reduction.col_bound
#print axioms Pencil.Reduction.model_of_columns
#print axioms Pencil.Reduction.rank_eq
#print axioms Pencil.Reduction.state_psd
#print axioms Pencil.Reduction.reduce_columns
#print axioms Pencil.Reduction.rotate_residual
#print axioms Pencil.Reduction.rotate_qubit
#print axioms Pencil.Reduction.reduction
#print axioms Pencil.Reduction.prepend
#print axioms Pencil.Reduction.rate_invariant
#print axioms Pencil.Reduction.basis_choice
