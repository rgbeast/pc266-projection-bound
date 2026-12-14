import StageB

/- Stage C. Strictness for a subspace generated inside the span of products. -/
noncomputable section
namespace Pencil.StageC
open Matrix Finset Complex FiniteDimensional Pencil.StageA Pencil.StageB
open scoped Matrix ComplexConjugate ComplexOrder
variable {a b k r s : Type} [Fintype a] [Fintype b] [Fintype k] [Fintype r] [Fintype s]

theorem gram_zero {Z : Matrix a b ℂ} (e : Z*Zᴴ = 0) : Z = 0 := by
  by_contra hn
  have hh := energy_trace Z
  rw [e,trace_zero] at hh
  exact (energy_pos hn).ne' (ofReal_eq_zero.mp hh)

variable [DecidableEq a] [DecidableEq b] [DecidableEq k] [DecidableEq r] [DecidableEq s]

/- A spectral inverse on the nonzero spectrum gives a projection with the
   same range as A. The construction also works for the zero matrix. -/
omit [DecidableEq k] in
theorem support_projection (A : Matrix a k ℂ) :
    ∃ P : Matrix a a ℂ, P.IsHermitian ∧ P*P=P ∧ P*A=A ∧ P.rank = A.rank := by
  let H := A*Aᴴ
  have hh : H.IsHermitian := by simp [H, IsHermitian]
  obtain ⟨U,d,hu,hv,hd⟩ := spectral hh
  change Uᴴ * H * U = D d at hd
  let f := fun i => (d i)⁻¹
  let g := fun i => d i * f i
  let V := fun Z : Matrix a a ℂ => U*Z*Uᴴ
  have prod (X Y : Matrix a a ℂ) : V X * V Y = V (X*Y) := by
    have e (Z : Matrix a a ℂ) : Uᴴ*(U*Z) = Z := by rw [← Matrix.mul_assoc, hu, Matrix.one_mul]
    simp only [V,Matrix.mul_assoc,e]
  have undo : V (D d) = H := by
    dsimp only [V]
    rw [← hd, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hv, Matrix.one_mul,
        Matrix.mul_assoc, hv, Matrix.mul_one]
  let P := V (D g)
  have herm : P.IsHermitian := by
    have hs : star (fun i => (g i : ℂ)) = (fun i => (g i : ℂ)) := by ext i; simp [Complex.star_def]
    simp [hs,P,V,IsHermitian,D,Function.comp_def,Matrix.mul_assoc, Complex.star_def]
  have fact : P = H * V (D f) := by
    rw [← undo,prod]
    simp [P,D,diagonal_mul_diagonal,g]
  have fix : P*H=H := by
    rw [← undo]
    change V (D g) * V (D d) = _
    rw [prod]
    ext i j
    by_cases h : d i = 0 <;> simp [D,diagonal_mul_diagonal,g,f,diagonal_apply,h]
  have ha : P*A=A := by
    apply sub_eq_zero.mp
    apply gram_zero
    have he : (P*A-A)*Aᴴ=0 := by
      rw [Matrix.sub_mul, Matrix.mul_assoc]
      exact sub_eq_zero.mpr fix
    rw [conjTranspose_sub,conjTranspose_mul,Matrix.mul_sub, ← Matrix.mul_assoc,he,
      Matrix.zero_mul, sub_self]
  refine ⟨P,herm,?_,ha,?_⟩
  · calc
      P*P = P*(H*V (D f)) := congrArg (P * ·) fact
      _ = P := by rw [← Matrix.mul_assoc, fix, ← fact]
  · apply le_antisymm
    · rw [fact]
      exact (rank_mul_le_left _ _).trans (rank_mul_le_left _ _)
    · exact ha ▸ rank_mul_le_left P A

open scoped Classical in
omit [DecidableEq k] in
theorem support_basis (A : Matrix a k ℂ) :
    ∃ (q : a → Prop) (L : Matrix a (Subtype q) ℂ),
      Lᴴ*L=1 ∧ L*Lᴴ*A=A ∧ Fintype.card (Subtype q)=A.rank := by
  obtain ⟨P,h,e,f,t⟩ := support_projection A
  obtain ⟨q,L,hl,el⟩ := frame h e
  refine ⟨q,L,hl,by rw [el,f],?_⟩
  rw [← t,← el,rank_self_mul_conjTranspose,← rank_conjTranspose_mul_self L,hl,rank_one]

omit [DecidableEq a] in
theorem left_inv {A : Matrix a k ℂ} (h : A.rank = Fintype.card k) :
    ∃ U : Matrix k a ℂ, U*A=1 := by
  have ht := (rank_transpose A).trans h
  have he : LinearMap.range Aᵀ.mulVecLin = ⊤ := by
    by_contra hn
    have g := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hn)
    rw [finrank_top,finrank_pi] at g
    exact (ne_of_lt g) ht
  have hs : Function.Surjective Aᵀ.mulVec := LinearMap.range_eq_top.mp he
  obtain ⟨B,hb⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hs
  exact ⟨Bᵀ,by simpa using congrArg Matrix.transpose hb⟩


omit [DecidableEq a] [DecidableEq b] [DecidableEq r] [DecidableEq s] in
theorem moved_entry (L : Matrix a r ℂ) (R : Matrix b s ℂ)
    (X : Matrix a b ℂ) (u : r → ℂ) (v : s → ℂ) :
    entry (Lᴴ*X*R) u v = entry X (L *ᵥ u) (R *ᵥ v) := by
  rw [entry_mat, entry_mat, star_mulVec, mulVec_mulVec, ← dotProduct_mulVec,
    mulVec_mulVec, Matrix.mul_assoc]

omit [DecidableEq a] in
theorem moved_mass (L : Matrix a r ℂ) (hl : Lᴴ*L=1) (u : r → ℂ) :
    mass (L *ᵥ u) = mass u := by
  apply Complex.ofReal_injective
  rw [← mass_dot, ← mass_dot, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hl, one_mulVec]

omit [DecidableEq a] [DecidableEq b] in
theorem compress_test {L : Matrix a r ℂ} {R : Matrix b s ℂ}
    (hl : Lᴴ*L=1) (hr : Rᴴ*R=1)
    {X Y : Matrix a b ℂ} {p : ℝ} (h : Test X Y p) :
    Test (Lᴴ*X*R) (Lᴴ*Y*R) p := by
  intro u v
  rw [moved_entry, moved_entry, ← moved_mass L hl u, ← moved_mass R hr v]
  exact h _ _

omit [DecidableEq a] [DecidableEq b] [DecidableEq r] [DecidableEq s] in
theorem compress_eq {L : Matrix a r ℂ} {R : Matrix b s ℂ} {X : Matrix a b ℂ}
    (l : L*Lᴴ*X=X) (t : X*(R*Rᴴ)=X) :
    energy (Lᴴ*X*R)=energy X ∧ (Lᴴ*X*R).rank = X.rank := by
  constructor
  · apply ofReal_injective
    rw [energy_trace,energy_trace,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc R Rᴴ,← Matrix.mul_assoc,
      Matrix.mul_assoc Lᴴ X, ← Matrix.mul_assoc X (R*Rᴴ), t,
      ← Matrix.mul_assoc X Xᴴ, ← Matrix.mul_assoc Lᴴ, trace_mul_comm _ L]
    simp only [← Matrix.mul_assoc, l]
  · have e : L*(Lᴴ*X*R)*Rᴴ=X := by
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,l,Matrix.mul_assoc,t]
    exact le_antisymm ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))
      (calc
        X.rank = (L*(Lᴴ*X*R)*Rᴴ).rank := by rw [e]
        _ ≤ _ := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _))

/- The two matrix factors store the left and right vectors as columns. -/
def slice (A : Matrix a k ℂ) (B : Matrix b k ℂ) (x : k → ℂ) :=
  A * diagonal x * Bᴴ

omit [DecidableEq a] [DecidableEq b] in
theorem slice_rank {A : Matrix a k ℂ} {B : Matrix b k ℂ}
    (ha : A.rank = Fintype.card k) (hb : B.rank = Fintype.card k) (x : k → ℂ) :
    (slice A B x).rank = (diagonal x).rank := by
  obtain ⟨U,hu⟩ := left_inv ha
  obtain ⟨V,hv⟩ := left_inv hb
  have e : U * slice A B x * Vᴴ = diagonal x := by
    rw [slice,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul, Matrix.mul_assoc,
        ← conjTranspose_mul,hv,conjTranspose_one,Matrix.mul_one]
  exact le_antisymm ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))
    (calc
      (diagonal x).rank = (U*slice A B x*Vᴴ).rank := by rw [e]
      _ ≤ _ := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _))

def Covered (E : Submodule ℂ (Matrix a b ℂ)) (A : Matrix a k ℂ) (B : Matrix b k ℂ) :=
  ∀ X ∈ E, ∃ x, X = slice A B x

omit [DecidableEq a] [DecidableEq b] [DecidableEq r] [DecidableEq s] in
theorem covered_fix {E : Submodule ℂ (Matrix a b ℂ)} {A : Matrix a k ℂ} {B : Matrix b k ℂ}
    (h : Covered E A B) {L : Matrix a r ℂ} {R : Matrix b s ℂ}
    (l : L*Lᴴ*A=A) (t : R*Rᴴ*B=B) {X : Matrix a b ℂ} (ex : X ∈ E) :
    L*Lᴴ*X=X ∧ X*(R*Rᴴ)=X := by
  obtain ⟨x,rfl⟩ := h X ex
  have e : Bᴴ*(R*Rᴴ)=Bᴴ := by simpa using congrArg Matrix.conjTranspose t
  unfold slice
  constructor
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,l]
  · rw [Matrix.mul_assoc,e]


omit [DecidableEq b] in
theorem scale_rank {z : ℂ} (hz : z ≠ 0) (X : Matrix a b ℂ) : (z • X).rank=X.rank := by
  have bound (w : ℂ) (Y : Matrix a b ℂ) : (w • Y).rank ≤ Y.rank := by
    simpa only [Matrix.smul_mul,Matrix.one_mul] using
      rank_mul_le_right (w • (1 : Matrix a a ℂ)) Y
  apply le_antisymm (bound z X)
  simpa only [inv_smul_smul₀ hz] using bound z⁻¹ (z • X)

theorem compressed_rigidity (E : Submodule ℂ (Matrix a b ℂ)) (hdim : 2 ≤ finrank ℂ E)
    {p : ℝ} (cap : ∀ Z ∈ E, spectralNorm Z ^ 2 ≤ p * frob Z ^ 2)
    {A : Matrix a k ℂ} {B : Matrix b k ℂ} (h : Covered E A B)
    (low : 2 * (Fintype.card k : ℝ) * p ≤ 3) :
    A.rank = Fintype.card k ∧ B.rank = Fintype.card k ∧
    ∀ Z ∈ E, Z ≠ 0 → (Z.rank : ℝ)*p=1 := by
  classical
  obtain ⟨q,L,hl,el,dl⟩ := support_basis A
  obtain ⟨u,R,hr,er,dr⟩ := support_basis B
  have comp {X : Matrix a b ℂ} (ex : X ∈ E) :=
    compress_eq (covered_fix h el er ex).1 (covered_fix h el er ex).2
  obtain ⟨X,ex,Y,ey,hx,hy,ho⟩ := two_vectors E hdim
  have hp := cap X ex
  rw [frob_sq,hx,mul_one] at hp
  have h0 := (sq_nonneg _).trans hp
  have ht := compress_test hl hr (from_norms E cap ex ey hx hy ho)
  have bd := test_bound h0 ht ((comp ex).1.trans hx) ((comp ey).1.trans hy)
  have ha : (Fintype.card (Subtype q) : ℝ) ≤ Fintype.card k := by
    rw [dl]; exact_mod_cast A.rank_le_card_width
  have hb : (Fintype.card (Subtype u) : ℝ) ≤ Fintype.card k := by
    rw [dr]; exact_mod_cast B.rank_le_card_width
  have pos : 0 < p := h0.lt_of_ne (by intro e; rw [← e,mul_zero] at bd; norm_num at bd)
  have e : (Fintype.card (Subtype q) : ℝ) + Fintype.card (Subtype u) = 2*Fintype.card k := by
    apply le_antisymm (by linarith)
    exact le_of_mul_le_mul_right (low.trans bd) pos
  refine ⟨?_,?_,?_⟩
  · rw [← dl]
    exact_mod_cast (show (Fintype.card (Subtype q) : ℝ) = Fintype.card k by linarith)
  · rw [← dr]
    exact_mod_cast (show (Fintype.card (Subtype u) : ℝ) = Fintype.card k by linarith)
  intro Z ez hn
  obtain ⟨w,hw⟩ := Pencil.StageA.normalize hn
  have enw : w ≠ 0 := by intro ew; simp [ew,energy] at hw
  have ew := E.smul_mem w ez
  obtain ⟨V,ev,hv,hov⟩ := extend_pair E hdim ew hw
  have hz := (comp ew).1.trans hw
  have hc := (cubic pos (compress_test hl hr (from_norms E cap ew ev hw hv hov))
    hz ((comp ev).1.trans hv) (le_antisymm (by rw [e]; exact low) bd)).1
  let T := Lᴴ*(w • Z)*R
  have tr := trace_rank (P := T*Tᴴ) (by simp [IsHermitian]) p
    (by rw [← Matrix.mul_assoc,show T*Tᴴ*T = (p:ℂ) • T from hc, Matrix.smul_mul])
  rw [← energy_trace,ofReal_re,hz,rank_self_mul_conjTranspose,(comp ew).2,scale_rank enw] at tr
  exact tr.symm


/- At one coefficient a chosen coordinate vanishes. At another coefficient
   every previously nonzero coordinate survives and this one returns. -/
theorem rank_drop (x y : k → ℂ) (i : k) (hi : x i ≠ 0) :
    ∃ t w : ℂ, (diagonal (y - t • x)).rank < (diagonal (y - w • x)).rank := by
  classical
  let t := y i / x i
  obtain ⟨w,hw⟩ := Infinite.exists_not_mem_finset (univ.image (fun j => y j / x j))
  have stay (j : k) (hj : x j ≠ 0) : (y - w • x) j ≠ 0 := by
    intro e
    have eq : y j = w * x j := sub_eq_zero.mp e
    exact hw (mem_image.mpr ⟨j,mem_univ _,(div_eq_iff hj).mpr eq⟩)
  have zero : (y - t • x) i = 0 := by
    simp [t,div_mul_cancel₀ _ hi]
  have sub (j : k) (h : (y - t • x) j ≠ 0) : (y - w • x) j ≠ 0 := by
    by_cases hz : x j = 0
    · simpa [hz] using h
    · exact stay _ hz
  refine ⟨t,w,?_⟩
  rw [rank_diagonal,rank_diagonal]
  let f : {j // (y - t • x) j ≠ 0} → {j // (y - w • x) j ≠ 0} :=
    fun j => ⟨j, sub j j.property⟩
  apply Fintype.card_lt_of_injective_not_surjective f
  · intro j l e
    have h := congrArg Subtype.val e
    exact Subtype.ext h
  · intro h
    obtain ⟨j,hj⟩ := h ⟨i,stay i hi⟩
    have e : j.val = i := congrArg Subtype.val hj
    exact j.property (e.symm ▸ zero)

omit [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] in
theorem slice_sub (A : Matrix a k ℂ) (B : Matrix b k ℂ) (x y : k → ℂ) (t : ℂ) :
    slice A B y - t • slice A B x = slice A B (y - t • x) := by
  have he : diagonal (y - t • x) = diagonal y - diagonal (t • x) := (diagonal_sub y (t • x)).symm
  simp only [slice,he, diagonal_smul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul,Matrix.smul_mul]

theorem strict_covered (E : Submodule ℂ (Matrix a b ℂ)) (hdim : 2 ≤ finrank ℂ E)
    {p : ℝ} (cap : ∀ Z ∈ E, spectralNorm Z ^ 2 ≤ p * frob Z ^ 2)
    {A : Matrix a k ℂ} {B : Matrix b k ℂ} (h : Covered E A B) :
    3 < 2 * (Fintype.card k : ℝ) * p := by
  by_contra! low
  obtain ⟨ha,hb,rank⟩ := compressed_rigidity E hdim cap h low
  obtain ⟨X,ex,Y,ey,hx,hy,ho⟩ := two_vectors E hdim
  obtain ⟨x,xe⟩ := h X ex
  obtain ⟨y,ye⟩ := h Y ey
  have hn : ∃ i, x i ≠ 0 := by
    by_contra! he
    have ez : x = 0 := funext he
    have ed : diagonal (0 : k → ℂ) = 0 := by ext; simp [diagonal_apply]
    simp [xe,ez,ed,slice,energy] at hx
  obtain ⟨i,hi⟩ := hn
  obtain ⟨t,w,lt⟩ := rank_drop x y i hi
  have all (z : ℂ) : ((diagonal (y - z • x)).rank : ℝ)*p=1 := by
    have nz : Y - z • X ≠ 0 := by
      intro e
      have f := sub_eq_zero.mp e
      rw [f,ip_smul,ip_self,hx] at ho
      simp at ho
      simp [f,ho,energy] at hy
    have e := rank _ (E.sub_mem ey (E.smul_mem z ex)) nz
    rw [xe,ye,slice_sub,slice_rank ha hb] at e
    exact e
  have hp : p ≠ 0 := by intro e; have := all t; simp [e] at this
  have eq := mul_right_cancel₀ hp ((all t).trans (all w).symm)
  exact lt.ne (by exact_mod_cast eq)


/- A product is represented by u v*. No independence or normalization is required. -/
def products (u : k → a → ℂ) (v : k → b → ℂ) :=
  Submodule.span ℂ (Set.range fun i => vecMulVec (u i) (star (v i)))

omit [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] in
theorem span_covered (E : Submodule ℂ (Matrix a b ℂ)) (u : k → a → ℂ) (v : k → b → ℂ)
    (h : E ≤ products u v) :
    Covered E (fun i j => u j i) (fun i j => v j i) := by
  let A : Matrix a k ℂ := fun i j => u j i
  let B : Matrix b k ℂ := fun i j => v j i
  let f : (k → ℂ) →ₗ[ℂ] Matrix a b ℂ :=
    { toFun := slice A B
      map_add' := by
        intro x y
        have he : diagonal (x + y) = diagonal x + diagonal y := (diagonal_add x y).symm
        simp only [slice,he,Matrix.mul_add,Matrix.add_mul]
      map_smul' := by
        intro z x
        simp only [slice,diagonal_smul,Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply] }
  have le : products u v ≤ LinearMap.range f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨fun j => if i=j then 1 else 0,?_⟩
    change slice A B _ = _
    ext l j
    rw [slice, Matrix.mul_apply]
    simp [Matrix.mul_diagonal,A,B,vecMulVec_apply]
  intro X ex
  obtain ⟨x,hx⟩ := le (h ex)
  exact ⟨x,hx.symm⟩

omit [DecidableEq k] in
theorem product_span (E : Submodule ℂ (Matrix a b ℂ)) (hdim : 2 ≤ finrank ℂ E)
    (u : k → a → ℂ) (v : k → b → ℂ) (h : E ≤ products u v)
    {p : ℝ} (cap : ∀ Z ∈ E, spectralNorm Z ^ 2 ≤ p * frob Z ^ 2) :
    3 < 2 * (Fintype.card k : ℝ) * p := by
  classical
  exact strict_covered E hdim cap (span_covered E u v h)

omit [DecidableEq k] in
theorem product_attained (E : Submodule ℂ (Matrix a b ℂ)) (hdim : 2 ≤ finrank ℂ E)
    (u : k → a → ℂ) (v : k → b → ℂ) (h : E ≤ products u v) :
    ∃ X ∈ E, frob X = 1 ∧
      (∀ Z ∈ E, spectralNorm Z ^ 2 ≤ spectralNorm X ^ 2 * frob Z ^ 2) ∧
      3 < 2*(Fintype.card k : ℝ)*spectralNorm X ^ 2 := by
  obtain ⟨X,ex,hx,cap,_⟩ := attained E hdim
  exact ⟨X,ex,hx,cap,product_span E hdim u v h cap⟩

#print axioms Pencil.StageC.compressed_rigidity
#print axioms Pencil.StageC.rank_drop
#print axioms Pencil.StageC.product_span
#print axioms Pencil.StageC.product_attained


omit [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] [DecidableEq k] in
theorem products_dim (u : k → a → ℂ) (v : k → b → ℂ) :
    finrank ℂ (products u v) ≤ Fintype.card k := by
  exact finrank_range_le_card (R := ℂ) (fun i => vecMulVec (u i) (star (v i)))

/- Drop d-2 arbitrary generators. Even if the list is redundant, intersecting
   with the remaining span loses at most d-2 dimensions of the sector. -/
omit [DecidableEq k] in
theorem sector (E : Submodule ℂ (Matrix a b ℂ)) (hdim : 2 ≤ finrank ℂ E)
    (u : k → a → ℂ) (v : k → b → ℂ) (h : E ≤ products u v)
    {p : ℝ} (cap : ∀ Z ∈ E, spectralNorm Z ^ 2 ≤ p * frob Z ^ 2) :
    3 < 2 * ((Fintype.card k : ℝ) - finrank ℂ E + 2) * p := by
  classical
  have hd : finrank ℂ E ≤ Fintype.card k :=
    (Submodule.finrank_mono h).trans (products_dim u v)
  obtain ⟨S,_,hs⟩ := Finset.exists_subset_card_eq
    (show finrank ℂ E - 2 ≤ (univ : Finset k).card by rw [card_univ]; omega)
  let U := products (fun i : ↥S => u i) (fun i : ↥S => v i)
  let V := products (fun i : ↥(Sᶜ) => u i) (fun i : ↥(Sᶜ) => v i)
  have le : products u v ≤ U ⊔ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases hi : i ∈ S
    · apply (show U ≤ U ⊔ V from le_sup_left)
      exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
    · apply (show V ≤ U ⊔ V from le_sup_right)
      exact Submodule.subset_span ⟨⟨i,mem_compl.mpr hi⟩,rfl⟩
  have du : finrank ℂ U ≤ finrank ℂ E - 2 := by
    rw [← hs,← Fintype.card_coe]
    exact products_dim _ _
  have lt : E ⊔ V ≤ U ⊔ V := sup_le (h.trans le) le_sup_right
  have mono : finrank ℂ ↥(E ⊔ V) ≤ finrank ℂ ↥(U ⊔ V) := Submodule.finrank_mono lt
  have dim : 2 ≤ finrank ℂ ↥(E ⊓ V) := by
    have e := Submodule.finrank_sup_add_finrank_inf_eq E V
    have f := Submodule.finrank_sup_add_finrank_inf_eq U V
    omega
  have bd := product_span (E ⊓ V) dim (fun i : ↥(Sᶜ) => u i) (fun i : ↥(Sᶜ) => v i)
    inf_le_right (p := p) (fun Z hz => cap Z hz.1)
  have cnt : (Fintype.card ↥(Sᶜ) : ℝ) = (Fintype.card k : ℝ) - finrank ℂ E + 2 := by
    rw [Fintype.card_coe, Finset.card_compl, hs, Nat.cast_sub (by omega), Nat.cast_sub hdim]
    push_cast
    ring
  rwa [cnt] at bd

omit [DecidableEq k] in
theorem half_sector (E : Submodule ℂ (Matrix a b ℂ)) (hdim : 2 ≤ finrank ℂ E)
    (u : k → a → ℂ) (v : k → b → ℂ) (h : E ≤ products u v)
    (half : Fintype.card k = 2 * finrank ℂ E)
    {p : ℝ} (cap : ∀ Z ∈ E, spectralNorm Z ^ 2 ≤ p * frob Z ^ 2) :
    3 / p - 4 < (Fintype.card k : ℝ) := by
  have e := sector E hdim u v h cap
  rw [half,Nat.cast_mul,Nat.cast_ofNat] at e ⊢
  have hp : 0 < p := by
    by_contra! h'
    have g := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ (2:ℝ) * (2 * finrank ℂ E - finrank ℂ E + 2) by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℂ E)]) h'
    linarith
  rw [sub_lt_iff_lt_add, div_lt_iff hp]
  linarith

#print axioms Pencil.StageC.sector
#print axioms Pencil.StageC.half_sector

end Pencil.StageC
