import StageA

/- Stage B. The entry point equality_iff characterizes equality in the matrix bound.
   Ortho3 and Blocks encode the two unitary bases by their column groups. -/
noncomputable section
namespace Pencil.StageB
open Matrix Finset Complex Pencil.StageA
open scoped Matrix ComplexConjugate
variable {n m : Type} [Fintype n] [Fintype m]

def restrictM (q : n → Prop) (X : Matrix n n ℂ) : Matrix (Subtype q) (Subtype q) ℂ :=
  fun i j => X i j

def ext0 (q : n → Prop) [DecidablePred q] (u : Subtype q → ℂ) : n → ℂ :=
  fun i => if h : q i then u ⟨i,h⟩ else 0

theorem ext_mass (q : n → Prop) [DecidablePred q] (u : Subtype q → ℂ) :
    mass (ext0 q u) = mass u := by
  unfold mass
  rw [← Fintype.sum_subtype_add_sum_subtype q]
  have neg (x : {i // ¬ q i}) : ¬ q x := x.property
  simp [ext0, Subtype.property, neg]

theorem ext_entry (q : n → Prop) [DecidablePred q] (X : Matrix n n ℂ)
    (u v : Subtype q → ℂ) :
    entry X (ext0 q u) (ext0 q v) = entry (restrictM q X) u v := by
  unfold entry
  rw [← Fintype.sum_subtype_add_sum_subtype q]
  have neg (x : {i // ¬ q i}) : ¬ q x := x.property
  simp [ext0, Subtype.property, neg, restrictM]
  apply sum_congr rfl
  intro i _
  rw [← Fintype.sum_subtype_add_sum_subtype q]
  simp [Subtype.property, neg]

theorem restrict_test (q : n → Prop) [DecidablePred q] {F G : Matrix n n ℂ} {p : ℝ}
    (h : Test F G p) : Test (restrictM q F) (restrictM q G) p := by
  intro u v
  simpa only [ext_entry, ext_mass] using h (ext0 q u) (ext0 q v)

theorem row_cap {F G : Matrix n n ℂ} {p : ℝ} (h : Test F G p) (i : n) :
    (∑ j, normSq (G i j)) ≤ p := by
  classical
  let u := fun j => if i = j then (1:ℂ) else 0
  let v := fun j => conj (G i j)
  have he : entry G u v = (mass v : ℂ) := by
    simp [entry, u, v, mass, apply_ite, Complex.mul_conj]
  have hu : mass u = 1 := by simp [u, mass, apply_ite]
  have hh := h u v
  rw [he, normSq_ofReal, hu, mul_one] at hh
  have hn := (le_add_of_nonneg_left (normSq_nonneg (entry F u v))).trans hh
  have hv : mass v = ∑ j, normSq (G i j) := by simp [mass, v]
  rw [← hv]
  rcases (mass_pos v).eq_or_lt with hz | hz
  · have hh' := h u u
    rw [hu, mul_one, mul_one] at hh'
    rw [← hz]
    exact (add_nonneg (normSq_nonneg _) (normSq_nonneg _)).trans hh'
  · exact le_of_mul_le_mul_right hn hz

/- Discarding the kernel costs at most p per omitted row and per omitted column. -/
theorem tail (q : n → Prop) [DecidablePred q] {F G : Matrix n n ℂ} {p : ℝ}
    (hg : G.IsHermitian) (h : Test F G p) :
    energy G ≤ energy (restrictM q G) +
      2 * ((Fintype.card n : ℝ) - Fintype.card (Subtype q)) * p := by
  let W := fun i j => normSq (G i j)
  let r := fun i => ∑ j, W i j
  let c := fun j => ∑ i : Subtype q, W i j
  have hr (i : n) : r i ≤ p := row_cap h i
  have hc (j : n) : c j ≤ p := by
    apply le_trans _ (hr j)
    change (∑ i : Subtype q, W i j) ≤ ∑ i, W j i
    rw [← Fintype.sum_subtype_add_sum_subtype q (W j)]
    apply le_trans _ (le_add_of_nonneg_right (sum_nonneg fun _ _ => normSq_nonneg _))
    apply sum_le_sum
    intro i _
    simp only [W, ← hg.apply i j, Complex.star_def, normSq_conj, le_refl]
  have e : energy G = energy (restrictM q G) +
      ∑ i : {i // ¬ q i}, (c i + r i) := by
    change (∑ i, r i) = _ + _
    rw [← Fintype.sum_subtype_add_sum_subtype q r, sum_add_distrib, ← add_assoc]
    congr 1
    dsimp only [r]
    rw [sum_comm, ← Fintype.sum_subtype_add_sum_subtype q]
    congr 1
    rw [sum_comm]
    rfl
  rw [e]
  apply add_le_add_left
  apply le_trans (sum_le_sum (s := univ) (fun (i : {i // ¬ q i}) _ => add_le_add (hc i) (hr i)))
  have ht := Fintype.sum_subtype_add_sum_subtype q (fun _ => (1:ℝ))
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at ht
  rw [sum_const, card_univ, nsmul_eq_mul]
  nlinarith only [congrArg (fun x : ℝ => x*p) ht]

theorem vec_cap {F G : Matrix n n ℂ} {p : ℝ} (hp : 0 < p) (h : Test F G p)
    (v : n → ℂ) (z : ℂ) :
    mass ((F + z • G) *ᵥ v) ≤ p * (1+normSq z) * mass v := by
  let w := (F + z • G) *ᵥ v
  let a := entry F w v
  let b := entry G w v
  have he : a + z*b = (mass w : ℂ) := by
    have e := entry_combo F G 1 z w v
    rw [one_smul, one_mul, entry_mat] at e
    exact e.symm.trans (mass_dot w)
  have hc : normSq (a + z*b) ≤ (1+normSq z)*(normSq a+normSq b) := by
    have ht : (1+normSq z)*(normSq a+normSq b) - normSq (a + z*b) =
        normSq (conj z*a - b) := by
      simp only [normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im]
      ring
    exact sub_nonneg.mp (ht.symm ▸ normSq_nonneg _)
  rw [he, normSq_ofReal] at hc
  change mass w ≤ _
  rcases (mass_pos w).eq_or_lt with hz | hz
  · rw [← hz]
    exact mul_nonneg (mul_nonneg hp.le (add_nonneg zero_le_one (normSq_nonneg _))) (mass_pos _)
  apply le_of_mul_le_mul_left _ hz
  have hh : normSq a + normSq b ≤ p * mass w * mass v := h w v
  linarith only [hc, mul_le_mul_of_nonneg_left hh (add_nonneg zero_le_one (normSq_nonneg z))]

/- A zero scalar gap forces a vector equality, including every perpendicular component. -/
theorem residual {F G : Matrix n n ℂ} {p : ℝ} (hp : 0 < p) (h : Test F G p)
    (u v : n → ℂ) (hu : mass u = 1) (z : ℂ) :
    let w := (F + z • G) *ᵥ v
    let gap := p+(1+normSq z)*mass v-2*(entry (F+z • G) u v).re
    0 ≤ gap ∧ (gap = 0 → w = (p : ℂ) • u) := by
  let w := (F + z • G) *ᵥ v
  have he : mass (w - (p:ℂ) • u) =
      mass w + p^2 * mass u - 2*p*(entry (F+z • G) u v).re := by
    rw [entry_mat]
    change _ = _ + _ - 2*p*(star u ⬝ᵥ w).re
    simp only [mass, dotProduct, re_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, Complex.star_def]
    apply sum_congr rfl
    intro i _
    simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, conj_re, conj_im]
    ring
  dsimp only
  rw [hu] at he
  have hh : mass w ≤ p * (1+normSq z) * mass v := vec_cap hp h v z
  have hn := mass_pos (w - (p:ℂ) • u)
  constructor
  · apply nonneg_of_mul_nonneg_right _ hp
    linarith only [hh,he,hn]
  · intro ht
    have hz : mass (w - (p:ℂ) • u) = 0 := by
      linarith only [hn,he,hh,congrArg (fun x : ℝ => x*p) ht]
    apply sub_eq_zero.mp
    funext i
    exact normSq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => normSq_nonneg _)).mp hz i (mem_univ i))

variable [DecidableEq n]
def D (d : n → ℝ) : Matrix n n ℂ := diagonal (fun i => (d i : ℂ))

theorem alpha (d : n → ℝ) (u : n → ℂ) :
    (entry (A d 0) u u).re = mass (D d *ᵥ u) := by
  have e : A d 0 = (D d)ᴴ * D d := by
    simp [A, D, diagonal_mul_diagonal, wt, pow_two, Complex.star_def, Function.comp_def]
  rw [e, entry_mat, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, mass_dot, ofReal_re]

theorem line_test {d : n → ℝ} {G : Matrix n n ℂ} {p : ℝ} (hp : 0 < p)
    (h : Test (D d) G p) (u : n → ℂ) (hu : mass u = 1) (t : ℝ) (z : ℂ)
    (hz : normSq z = 1) :
    let a := (entry (A d 0) u u).re
    let x := entry (M d 0 G) u u
    let gap := p-a-(2*t*(z*x).re-t^2*a)
    0 ≤ gap ∧ (gap = 0 →
      (A d 0 + (z*t) • M d 0 G) *ᵥ u = (p:ℂ) • u) := by
  have ha : D d * D d = A d 0 := by
    simp [A,D,diagonal_mul_diagonal,wt,pow_two]
  have hm : G * D d = M d 0 G := by simp [M,D,shift]
  have h₁ : entry (D d + (z*t) • G) u (D d *ᵥ u) =
      entry (A d 0) u u + (z*t)*entry (M d 0 G) u u := by
    have h₂ := entry_combo (A d 0) (M d 0 G) 1 (z*t) u u
    rw [one_smul, one_mul] at h₂
    rw [← h₂, entry_mat, entry_mat, mulVec_mulVec, Matrix.add_mul, Matrix.smul_mul, ha, hm]
  have hh := residual hp h u (D d *ᵥ u) hu (z*t)
  dsimp only at hh ⊢
  rw [h₁, add_re, mul_right_comm z, mul_re, ofReal_im, ofReal_re, mul_zero, sub_zero,
    normSq_mul, hz, normSq_ofReal, ← alpha, mulVec_mulVec, Matrix.add_mul, Matrix.smul_mul,
    ha, hm] at hh
  exact ⟨by linarith only [hh.1], fun he => hh.2 (by linarith only [he])⟩

def slack (d : n → ℝ) (G L : Matrix n n ℂ) (p : ℝ) (z : ℂ) :=
  (Fintype.card n : ℝ)*p - (trace (A d 0)).re -
    (2*(z * trace (M d 0 G * L)).re - (trace (L * A d 0 * L)).re)

/- Sum in an eigenbasis of L. Equality forces all column identities simultaneously. -/
theorem variational_eq {d : n → ℝ} {G L : Matrix n n ℂ} {p : ℝ} (hp : 0 < p)
    (h : Test (D d) G p) (hL : L.IsHermitian) (z : ℂ) (hz : normSq z = 1) :
    0 ≤ slack d G L p z ∧ (slack d G L p z = 0 →
      A d 0 + z • (M d 0 G * L) = (p:ℂ) • (1 : Matrix n n ℂ)) := by
  obtain ⟨U,t,h₁,h₂,ht⟩ := spectral hL
  let u := fun i j => U j i
  let g := fun i => p - (entry (A d 0) (u i) (u i)).re -
    (2*t i*(z * entry (M d 0 G) (u i) (u i)).re - t i^2*(entry (A d 0) (u i) (u i)).re)
  have he : slack d G L p z = ∑ i, g i := by
    unfold slack
    rw [(tr_eig L U t h₂ ht (M d 0 G)).1, (tr_eig L U t h₂ ht (A d 0)).2,
      tr_basis U h₂ (A d 0)]
    rw [show (Fintype.card n : ℝ)*p = ∑ _i : n, p by rw [sum_const, card_univ, nsmul_eq_mul]]
    simp only [re_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    dsimp only [g,u]
    rw [column_entry, column_entry, ← mul_assoc z, ← ofReal_pow]
    simp only [mul_re, mul_im, ofReal_im, ofReal_re]
    ring
  have hh (i : n) := line_test hp h (u i) (column_unit U h₁ i) (t i) z hz
  have hn (i : n) (_ : i ∈ univ) : 0 ≤ g i := (hh i).1
  rw [he]
  refine ⟨sum_nonneg hn, ?_⟩
  intro hs
  have lu : L * U = U * diagonal (fun i => (t i : ℂ)) := by
    rw [← ht, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h₂, Matrix.one_mul]
  have eq : (A d 0 + z • (M d 0 G * L)) * U = (p:ℂ) • U := by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, lu, ← Matrix.mul_assoc]
    ext i j
    have e := congrFun ((hh j).2 ((sum_eq_zero_iff_of_nonneg hn).mp hs j (mem_univ j))) i
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, u, Matrix.add_apply,
      Matrix.smul_apply, add_mul, sum_add_distrib, mul_assoc, ← mul_sum] at e
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_diagonal,
      smul_eq_mul, smul_eq_mul, mul_left_comm, mul_comm _ (t j : ℂ)]
    simp only [Matrix.mul_apply, ← mul_assoc]
    linear_combination e
  have key := congrArg (fun B => B * Uᴴ) eq
  simpa only [Matrix.mul_assoc, h₂, Matrix.mul_one, Matrix.smul_mul] using key

theorem coeffB {G : Matrix n n ℂ} (hG : G.IsHermitian) (d : n → ℝ) (e : ℝ)
    (he : ∀ i, 0 < wt (d i) e) (i j : n) :
    let a := wt (d i) e
    let b := wt (d j) e
    let x := M d e G i j
    let l := R (witness d e G) j i
    let k := J (witness d e G) j i
    2*(x*l).re-b*normSq l + (2*(x*k).im-b*normSq k) = 2*normSq (G i j)*b/(a+b) := by
  have hx : normSq (M d e G i j) = normSq (G i j)*wt (d j) e := by
    rw [M, Matrix.mul_diagonal, normSq_mul, shift_sq]
  have hy : normSq (M d e G j i) = normSq (G i j)*wt (d i) e := by
    rw [M, Matrix.mul_diagonal, normSq_mul, shift_sq, ← hG.apply j i, Complex.star_def, normSq_conj]
  dsimp only [R, J, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    conjTranspose_apply, Complex.star_def, witness]
  rw [add_comm (wt (d j) e) (wt (d i) e)]
  exact gain _ _ _ _ _ (add_pos (he _) (he _)) hx hy

omit [DecidableEq n] in
theorem balanceB {G : Matrix n n ℂ} (hG : G.IsHermitian) (d : n → ℝ)
    (e : ℝ) (he : ∀ i, 0 < wt (d i) e) :
    ∑ i, ∑ j, 2*normSq (G i j)*wt (d j) e/(wt (d i) e+wt (d j) e) = energy G := by
  let f := fun i j => 2*normSq (G i j)*wt (d j) e/(wt (d i) e+wt (d j) e)
  have h (i j : n) : f i j + f j i = 2*normSq (G i j) := by
    dsimp only [f]
    rw [← hG.apply j i, Complex.star_def, normSq_conj, add_comm (wt (d j) e)]
    have hpos := add_pos (he i) (he j)
    rw [← add_div, div_eq_iff hpos.ne']
    ring
  have ht : ∑ i, ∑ j, (f i j + f j i) = 2 * energy G := by
    simp only [h, energy, mul_sum]
  simp only [sum_add_distrib] at ht
  rw [sum_comm (f := fun i j => f j i)] at ht
  change ∑ i, ∑ j, f i j = energy G
  linarith

theorem diag_energy (d : n → ℝ) : energy (D d) = ∑ i, d i^2 := by
  simp [energy, D, diagonal_apply, pow_two, apply_ite]

/- On the support of d the two tests have no regularization error. -/
theorem exact_gain {d : n → ℝ} {G : Matrix n n ℂ}
    (hd : ∀ i, d i ≠ 0) (hg : G.IsHermitian) (p : ℝ) :
    slack d G (R (witness d 0 G)) p 1 + slack d G (J (witness d 0 G)) p (-I) =
      2*((Fintype.card n : ℝ)*p-energy (D d))-energy G := by
  let C := witness d 0 G
  have he (i : n) : 0 < wt (d i) 0 := by simpa [wt] using sq_pos_of_ne_zero (hd i)
  have eg : energy G =
      (2*(trace (M d 0 G * R C)).re - (trace (R C * A d 0 * R C)).re) +
      (2*(trace (M d 0 G * J C)).im - (trace (J C * A d 0 * J C)).re) := by
    rw [← balanceB hg d 0 he, cost d 0 (hR C), cost d 0 (hJ C)]
    simp only [trace, diag_apply, Matrix.mul_apply, re_sum, im_sum, mul_sum,
      ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    exact (coeffB hg d 0 he i j).symm
  have ha : (trace (A d 0)).re = energy (D d) := by
    simp [A, trace_diagonal, re_sum, wt, diag_energy]
    simp only [← ofReal_pow, ofReal_re]
  rw [slack, slack, ha, one_mul, neg_mul, neg_re, I_mul_re, neg_neg]
  change _ = _ - energy G
  dsimp only [C] at eg
  linarith only [eg]

theorem equations {B C H : Matrix n n ℂ}
    (hH : H.IsHermitian) (h₁ : B * R C = H) (h₂ : (-I) • (B * J C) = H) :
    B * H = 0 := by
  have ha : B * C + B * Cᴴ = H := by simpa [R, Matrix.mul_add] using h₁
  have hb : B * Cᴴ - B * C = H := by
    simpa [J, Matrix.mul_smul, smul_smul, Matrix.mul_sub] using h₂
  have hc : B * C = 0 := by
    ext i j
    have e := congrArg (fun Z : Matrix n n ℂ => Z i j) (ha.trans hb.symm)
    simp only [Matrix.add_apply, Matrix.sub_apply] at e
    rw [Matrix.zero_apply]
    linear_combination (norm := ring) e / 2
  rw [hc, zero_add] at ha
  have he := congrArg Matrix.conjTranspose ha
  rw [conjTranspose_mul, conjTranspose_conjTranspose, hH.eq] at he
  rw [← he, ← Matrix.mul_assoc, hc, Matrix.zero_mul]

theorem invertible_case {d : n → ℝ} {G : Matrix n n ℂ} {p : ℝ}
    (hp : 0 < p) (hd : ∀ i, d i ≠ 0) (hg : G.IsHermitian) (ht : Test (D d) G p)
    (he : 2*((Fintype.card n : ℝ)*p-energy (D d)) ≤ energy G) :
    (∀ i, d i^2 = p) ∧ G = 0 := by
  let C := witness d 0 G
  have h₁ := variational_eq hp ht (hR C) 1 (by simp)
  have h₂ := variational_eq hp ht (hJ C) (-I) (by simp)
  have h₀ : slack d G (R C) p 1 + slack d G (J C) p (-I) ≤ 0 := by
    rw [show C = witness d 0 G from rfl, exact_gain hd hg]
    exact sub_nonpos.mpr he
  have hr := h₁.2 (by linarith only [h₁.1,h₂.1,h₀])
  have hj := h₂.2 (by linarith only [h₁.1,h₂.1,h₀])
  rw [one_smul] at hr
  let H := (p:ℂ) • (1 : Matrix n n ℂ) - A d 0
  have ha : H = diagonal (fun i => ((p-d i^2 : ℝ) : ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [H, A, diagonal_apply, Matrix.one_apply, h, wt]
  have hH : H.IsHermitian := by
    rw [ha]
    simp [IsHermitian, Complex.star_def, Function.comp_def]
  have e : M d 0 G * H = 0 :=
    equations hH (eq_sub_of_add_eq' hr) (eq_sub_of_add_eq' hj)
  have hcol (j : n) (hn : d j^2 ≠ p) (i : n) : G i j = 0 := by
    rw [ha] at e
    have ee := congrArg (fun Z : Matrix n n ℂ => Z i j) e
    have hn' := sub_ne_zero.mpr (Ne.symm hn)
    simp only [M, Matrix.mul_diagonal, shift, ofReal_zero, zero_mul, add_zero,
      Matrix.zero_apply] at ee
    exact (mul_eq_zero.mp ((mul_eq_zero.mp ee).resolve_right (ofReal_ne_zero.mpr hn'))).resolve_right
      (ofReal_ne_zero.mpr (hd j))
  have hs (i : n) : d i^2 = p := by
    by_contra hn
    have hz (j : n) : M d 0 G i j = 0 := by
      rw [M, Matrix.mul_diagonal, ← hg.apply i j, hcol i hn]
      simp
    have ee := congrArg (fun Z : Matrix n n ℂ => Z i i) hr
    simp [Matrix.mul_apply, hz, A, wt] at ee
    exact hn (ofReal_injective (by simpa using ee))
  refine ⟨hs, ?_⟩
  have hz : energy G = 0 := by
    have sl := exact_gain hd hg p
    have hmass : energy (D d) = (Fintype.card n : ℝ)*p := by
      simp [diag_energy, hs]
    rw [hmass] at sl
    dsimp only [C] at h₁ h₂
    by_contra hn
    have hh := energy_pos (X := G) (fun hg0 => hn (by simp [hg0,energy]))
    linarith only [sl,h₁.1,h₂.1,hh]
  exact Classical.byContradiction fun hn => (energy_pos hn).ne' hz

theorem diag_rigid {d : n → ℝ} {G : Matrix n n ℂ} {p : ℝ}
    (hp : 0 < p) (hg : G.IsHermitian) (ht : Test (D d) G p)
    (he : 2*((Fintype.card n : ℝ)*p-energy (D d)) ≤ energy G) :
    (∀ i, d i ≠ 0 → d i ^ 2 = p) ∧ (∀ i j, d i ≠ 0 → d j ≠ 0 → G i j = 0) := by
  classical
  let q := fun i => d i ≠ 0
  let f : Subtype q → ℝ := fun i => d i
  have hd : restrictM q (D d) = D f := by
    ext i j
    simp [restrictM,D,diagonal_apply,Subtype.ext_iff,f]
  have ht' := restrict_test q ht
  rw [hd] at ht'
  have hg' : (restrictM q G).IsHermitian := by
    ext i j
    exact hg.apply i j
  have hmass : energy (D d) = energy (D f) := by
    rw [diag_energy, diag_energy, ← Fintype.sum_subtype_add_sum_subtype q (fun i => d i^2)]
    have hz (i : {i // ¬ q i}) : d i = 0 := not_ne_iff.mp i.property
    simp [hz, f]
  have eq := tail q hg ht
  rw [hmass] at he
  have h := invertible_case hp (d := f) (fun i => i.property) hg' ht' (by linarith)
  exact ⟨fun i hi => h.1 ⟨i,hi⟩, fun i j hi hj =>
    congrArg (fun Z : Matrix (Subtype q) (Subtype q) ℂ => Z ⟨i,hi⟩ ⟨j,hj⟩) h.2⟩

theorem hermitian_rigid {F G : Matrix n n ℂ} {p : ℝ} (hp : 0 < p)
    (hf : F.IsHermitian) (hg : G.IsHermitian) (ht : Test F G p)
    (he : 2*((Fintype.card n : ℝ)*p-energy F) ≤ energy G) :
    F * F * F = (p:ℂ) • F ∧ F * G * F = 0 := by
  obtain ⟨U,d,hu,hv,hd⟩ := spectral hf
  change Uᴴ * F * U = D d at hd
  have hg' : (Uᴴ * G * U).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul,
        conjTranspose_conjTranspose, hg.eq, Matrix.mul_assoc]
  have ht' : Test (D d) (Uᴴ * G * U) p := by
    rw [← hd]
    intro u v
    rw [entry_move, entry_move, ← mass_move U hu u, ← mass_move U hu v]
    exact ht _ _
  have hh := diag_rigid hp hg' ht' (by rw [← hd,energy_move G U hv,energy_move F U hv]; exact he)
  have hc : D d * D d * D d = (p:ℂ) • D d := by
    ext i j
    by_cases h : i = j
    · subst j
      by_cases hi : d i = 0
      · simp [D, Matrix.diagonal_mul_diagonal, hi]
      · simp [D, Matrix.diagonal_mul_diagonal, ← hh.1 i hi, pow_two]
    · simp [D, Matrix.diagonal_mul_diagonal, diagonal_apply,h]
  have hz : D d * (Uᴴ * G * U) * D d = 0 := by
    ext i j
    rw [D, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.zero_apply]
    by_cases hi : d i = 0
    · simp [hi]
    by_cases hj : d j = 0
    · simp [hj]
    rw [hh.2 i j hi hj, mul_zero, zero_mul]
  have undo (X : Matrix n n ℂ) : U * (Uᴴ * X * U) * Uᴴ = X := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hv, Matrix.one_mul, Matrix.mul_assoc,
      hv, Matrix.mul_one]
  have undo3 (X Y Z : Matrix n n ℂ) :
      U * ((Uᴴ * X * U) * (Uᴴ * Y * U) * (Uᴴ * Z * U)) * Uᴴ = X*Y*Z := by
    have e (V : Matrix n n ℂ) : U * (Uᴴ * V) = V := by rw [← Matrix.mul_assoc, hv, Matrix.one_mul]
    simp only [Matrix.mul_assoc, hv, Matrix.mul_one, e]
  rw [← hd] at hc hz
  constructor
  · rw [← undo3 F F F, hc, Matrix.mul_smul, Matrix.smul_mul, undo]
  · rw [← undo3 F G F, hz, Matrix.mul_zero, Matrix.zero_mul]

omit [DecidableEq n] in
theorem cubic {X Y : Matrix n m ℂ} {p : ℝ} (hp : 0 < p) (h : Test X Y p)
    (hx : energy X = 1) (hy : energy Y = 1)
    (he : ((Fintype.card n : ℝ)+Fintype.card m)*p = 3) :
    X * Xᴴ * X = (p:ℂ) • X ∧ X * Yᴴ * X = 0 := by
  classical
  have hh := hermitian_rigid hp (dil_herm X) (dil_herm Y) (test_dil h hp.le)
    (by rw [energy_dil,energy_dil,hx,hy,Fintype.card_sum,Nat.cast_add]; linarith)
  constructor
  · ext i j
    have e := congrArg (fun Z : Matrix (n ⊕ m) (n ⊕ m) ℂ => Z (.inl i) (.inr j)) hh.1
    simpa [dil, fromBlocks_multiply] using e
  · ext i j
    have e := congrArg (fun Z : Matrix (n ⊕ m) (n ⊕ m) ℂ => Z (.inl i) (.inr j)) hh.2
    simpa [dil, fromBlocks_multiply] using e

/- The diagonal entries of the spectral form are zero or p. Count their support. -/
theorem trace_rank {P : Matrix n n ℂ} (h : P.IsHermitian) (p : ℝ)
    (he : P*P = (p:ℂ) • P) :
    (trace P).re = P.rank * p := by
  obtain ⟨U,d,_hu,hv,hd⟩ := spectral h
  have hh : D d * D d = (p:ℂ) • D d := by
    change Uᴴ * P * U = D d at hd
    rw [← hd]
    have e (V : Matrix n n ℂ) : U * (Uᴴ * V) = V := by rw [← Matrix.mul_assoc, hv, Matrix.one_mul]
    simp only [Matrix.mul_assoc, e]
    rw [← Matrix.mul_assoc P P, he, Matrix.smul_mul, Matrix.mul_smul]
  have e (i : n) : d i = 0 ∨ d i = p := by
    have ee := congrArg (fun Z : Matrix n n ℂ => Z i i) hh
    simp [D, Matrix.diagonal_mul_diagonal] at ee
    have eq : d i * d i = p * d i := ofReal_injective (by simpa using ee)
    rcases mul_eq_zero.mp (show (d i - p)*d i = 0 by linarith) with hz|hz
    · exact Or.inr (sub_eq_zero.mp hz)
    · exact Or.inl hz
  let q := fun i => d i ≠ 0
  classical
  have hr : P.rank = (D d).rank := by
    change Uᴴ * P * U = D d at hd
    apply le_antisymm
    · have hundo : U * D d * Uᴴ = P := by
        rw [← hd, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hv, Matrix.one_mul,
          Matrix.mul_assoc, hv, Matrix.mul_one]
      calc
        P.rank = (U * D d * Uᴴ).rank := by rw [hundo]
        _ ≤ _ := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    · rw [← hd]
      exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  have hc : (D d).rank = Fintype.card (Subtype q) := by
    rw [D, rank_diagonal]
    simp [q]
  rw [hr, hc]
  rw [tr_basis U hv P, hd, re_sum]
  simp only [diagonal_apply_eq, ofReal_re]
  rw [← Fintype.sum_subtype_add_sum_subtype q]
  have e₁ (i : Subtype q) : d i = p := (e i).resolve_left i.property
  have e₂ (i : {i // ¬ q i}) : d i = 0 := not_ne_iff.mp i.property
  simp [e₁,e₂]

open FiniteDimensional

variable [DecidableEq m]
omit [DecidableEq n] in
theorem stageB (E : Submodule ℂ (Matrix n m ℂ)) (hdim : 2 ≤ finrank ℂ E) (p : ℝ)
    (cap : ∀ Z ∈ E, spectralNorm Z ^ 2 ≤ p * frob Z ^ 2)
    (he : ((Fintype.card n : ℝ)+Fintype.card m)*p = 3) :
    ∃ s : ℕ, (s:ℝ)*p = 1 ∧ Fintype.card n + Fintype.card m = 3*s ∧
      ∃ X ∈ E, ∃ Y ∈ E, energy X = 1 ∧ energy Y = 1 ∧ ip X Y = 0 ∧
        X * Xᴴ * X = (p:ℂ) • X ∧ X * Yᴴ * X = 0 ∧
        Y * Yᴴ * Y = (p:ℂ) • Y ∧ Y * Xᴴ * Y = 0 := by
  classical
  obtain ⟨X,ex,Y,ey,hx,hy,ho⟩ := two_vectors E hdim
  have hp : 0 < p := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ (Fintype.card n : ℝ)+Fintype.card m by positivity) h
    linarith
  have h := from_norms E cap ex ey hx hy ho
  have h' : Test Y X p := fun u v => by rw [add_comm]; exact h u v
  obtain ⟨cx,xy⟩ := cubic hp h hx hy he
  obtain ⟨cy,yx⟩ := cubic hp h' hy hx he
  let s := (X * Xᴴ).rank
  have hs := trace_rank (P := X * Xᴴ) (by unfold Matrix.IsHermitian; simp) p
    (by rw [← Matrix.mul_assoc, cx, Matrix.smul_mul])
  rw [← energy_trace, ofReal_re, hx] at hs
  refine ⟨s, hs.symm, ?_, X, ex, Y, ey, hx, hy, ho, cx, xy, cy, yx⟩
  have e : (Fintype.card n : ℝ)+Fintype.card m = 3*(s:ℝ) := by
    apply mul_right_cancel₀ hp.ne'
    rw [he, mul_assoc, ← hs, mul_one]
  exact_mod_cast e

theorem square_dvd (E : Submodule ℂ (Matrix n n ℂ)) (hdim : 2 ≤ finrank ℂ E) (p : ℝ)
    (cap : ∀ Z ∈ E, spectralNorm Z ^ 2 ≤ p * frob Z ^ 2)
    (he : 2*(Fintype.card n : ℝ)*p = 3) : 3 ∣ Fintype.card n := by
  obtain ⟨s,_,hs,_⟩ := stageB E hdim p cap (by rw [← two_mul]; exact he)
  omega

#print axioms Pencil.StageB.cubic
#print axioms Pencil.StageB.stageB
#print axioms Pencil.StageB.square_dvd

omit [DecidableEq n] [DecidableEq m] in
theorem extend_pair (E : Submodule ℂ (Matrix n m ℂ)) (hdim : 2 ≤ finrank ℂ E)
    {X : Matrix n m ℂ} (hx : X ∈ E) (hz : energy X = 1) :
    ∃ Y ∈ E, energy Y = 1 ∧ ip X Y = 0 := by
  classical
  have hne : X ≠ 0 := by
    intro h
    change energy X = 1 at hz
    simp [h, energy] at hz
  have hnot : ¬ E ≤ Submodule.span ℂ {X} := by
    intro hh
    have ht := Submodule.finrank_mono hh
    change finrank ℂ E ≤ finrank ℂ (Submodule.span ℂ {X}) at ht
    rw [finrank_span_singleton hne] at ht
    omega
  have hY : ∃ Y ∈ E, Y ∉ Submodule.span ℂ {X} := by
    by_contra! h
    exact hnot fun Y hy => h Y hy
  obtain ⟨Y,hy,hout⟩ := hY
  let Z := Y - ip X Y • X
  have hZ : Z ≠ 0 := fun h =>
    hout (Submodule.mem_span_singleton.mpr ⟨ip X Y, (sub_eq_zero.mp h).symm⟩)
  obtain ⟨w,hw⟩ := normalize hZ
  refine ⟨w • Z,E.smul_mem w (E.sub_mem hy (E.smul_mem _ hx)),hw,?_⟩
  change energy X = 1 at hz
  rw [ip_smul, show Z = Y - ip X Y • X from rfl, ip_sub, ip_smul, ip_self, hz]
  simp

omit [DecidableEq n] in
theorem all_cubic (E : Submodule ℂ (Matrix n m ℂ)) (hdim : 2 ≤ finrank ℂ E) {p : ℝ}
    (cap : ∀ Z ∈ E, spectralNorm Z ^ 2 ≤ p * frob Z ^ 2)
    (he : ((Fintype.card n : ℝ)+Fintype.card m)*p = 3)
    {X : Matrix n m ℂ} (ex : X ∈ E) :
    X * Xᴴ * X = ((p * energy X : ℝ):ℂ) • X := by
  by_cases h : X = 0
  · simp [h]
  obtain ⟨z,hz⟩ := Pencil.StageA.normalize h
  have ez := E.smul_mem z ex
  obtain ⟨Y,ey,hy,ho⟩ := extend_pair E hdim ez hz
  have hp : 0 < p := by
    by_contra! h'
    have := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ (Fintype.card n : ℝ)+Fintype.card m by positivity) h'
    linarith
  have hc := (cubic hp (from_norms E cap ez ey hz hy ho) hz hy he).1
  rw [energy_smul] at hz
  have hn : z ≠ 0 := by intro e; simp [e] at hz
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_comm (p:ℂ) z] at hc
  have hh := smul_right_injective _ hn hc
  rw [smul_smul, Complex.star_def, Complex.mul_conj] at hh
  rw [← one_smul ℂ (X * Xᴴ * X), ← ofReal_one, ← hz, ofReal_mul, mul_comm,
    MulAction.mul_smul, hh, smul_smul, ofReal_mul, mul_comm]

theorem square_strict (E : Submodule ℂ (Matrix n n ℂ)) (hdim : 2 ≤ finrank ℂ E)
    (hn : ¬ 3 ∣ Fintype.card n) :
    ∃ X ∈ E, frob X = 1 ∧ 3 < 2*(Fintype.card n : ℝ)*spectralNorm X ^ 2 := by
  obtain ⟨X,ex,hx,cap,hl⟩ := attained E hdim
  rw [← two_mul] at hl
  exact ⟨X,ex,hx,hl.lt_of_ne (fun he => hn (square_dvd E hdim _ cap he.symm))⟩

#print axioms Pencil.StageB.all_cubic
#print axioms Pencil.StageB.square_strict

omit [DecidableEq n] in
theorem mixed (E : Submodule ℂ (Matrix n m ℂ)) (hdim : 2 ≤ finrank ℂ E) {p : ℝ}
    (cap : ∀ Z ∈ E, spectralNorm Z ^ 2 ≤ p * frob Z ^ 2)
    (he : ((Fintype.card n : ℝ)+Fintype.card m)*p = 3)
    {X Y : Matrix n m ℂ} (ex : X ∈ E) (ey : Y ∈ E)
    (hx : energy X = 1) (hy : energy Y = 1) (ho : ip X Y = 0) :
    X * Xᴴ * Y + Y * Xᴴ * X = (p:ℂ) • Y ∧
    Y * Yᴴ * X + X * Yᴴ * Y = (p:ℂ) • X := by
  have hp : 0 < p := by
    by_contra! h'
    have := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ (Fintype.card n : ℝ)+Fintype.card m by positivity) h'
    linarith
  have h := from_norms E cap ex ey hx hy ho
  have h' : Test Y X p := fun u v => by rw [add_comm]; exact h u v
  obtain ⟨cx,xy⟩ := cubic hp h hx hy he
  obtain ⟨cy,yx⟩ := cubic hp h' hy hx he
  have a := all_cubic E hdim cap he (E.add_mem ex ey)
  have b := all_cubic E hdim cap he (E.sub_mem ex ey)
  have ea : energy (X + Y) = 1 + 1 := by simpa using combo hx hy ho 1 1
  have eb : energy (X - Y) = 1 + 1 := by
    simpa [sub_eq_add_neg] using combo hx hy ho 1 (-1)
  simp only [ea, eb, conjTranspose_add, conjTranspose_sub, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, cx, cy, xy, yx] at a b
  constructor <;> ext i j
  all_goals
    have e := congrArg (fun Z : Matrix n m ℂ => Z i j) a
    have f := congrArg (fun Z : Matrix n m ℂ => Z i j) b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, Matrix.smul_apply,
      smul_eq_mul, ofReal_mul, ofReal_add, ofReal_one] at e f ⊢
  · linear_combination (norm := ring) e / 2 - f / 2
  · linear_combination (norm := ring) e / 2 + f / 2

#print axioms Pencil.StageB.mixed

theorem complement {P : Matrix n n ℂ} (h : P.IsHermitian) (p : ℝ)
    (he : P*P = (p:ℂ) • P) (ht : (trace P).re = 1) :
    ∃ k : ℕ, (Fintype.card n : ℝ)*p - 1 = k*p := by
  let Q := (p:ℂ) • (1 : Matrix n n ℂ) - P
  have hq : Q.IsHermitian := by simp [Q, Matrix.IsHermitian,h.eq]
  have e : Q * Q = (p:ℂ) • Q := by
    simp only [Q, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, he, smul_sub, sub_self, sub_zero]
  let k := Q.rank
  have hk := trace_rank hq p e
  refine ⟨k, ?_⟩
  simpa [Q, trace_sub, trace_smul, trace_one, ht, mul_re, mul_comm] using hk

omit [DecidableEq n] in
theorem block_sizes (E : Submodule ℂ (Matrix n m ℂ)) (hdim : 2 ≤ finrank ℂ E) {p : ℝ}
    (cap : ∀ Z ∈ E, spectralNorm Z ^ 2 ≤ p * frob Z ^ 2)
    (he : ((Fintype.card n : ℝ)+Fintype.card m)*p = 3) :
    ∃ h k : ℕ, Fintype.card n = h+2*k ∧ Fintype.card m = 2*h+k ∧
      ((h:ℝ)+k)*p = 1 := by
  classical
  obtain ⟨s,hs,_,X,_,Y,_,hx,_,_,cx,_⟩ := stageB E hdim p cap he
  have htr : (trace (X * Xᴴ)).re = 1 := by rw [← energy_trace,ofReal_re,hx]
  obtain ⟨k,hk⟩ := complement (P := X * Xᴴ) (by unfold Matrix.IsHermitian; simp) p
    (by rw [← Matrix.mul_assoc, cx, Matrix.smul_mul]) htr
  obtain ⟨h,hh⟩ := complement (P := Xᴴ * X) (by unfold Matrix.IsHermitian; simp) p
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc X Xᴴ, cx, Matrix.mul_smul])
    (by rw [trace_mul_comm]; exact htr)
  have hp : p ≠ 0 := by intro e; simp [e] at hs
  refine ⟨h,k,?_,?_,by linarith⟩
  · have e : (Fintype.card n : ℝ) = h + 2*(k:ℝ) := by
      apply mul_right_cancel₀ hp
      linarith
    exact_mod_cast e
  · have e : (Fintype.card m : ℝ) = 2*(h:ℝ)+k := by
      apply mul_right_cancel₀ hp
      linarith
    exact_mod_cast e

#print axioms Pencil.StageB.block_sizes

open scoped ComplexOrder in
omit [DecidableEq n] in
theorem constant_rank (E : Submodule ℂ (Matrix n m ℂ)) (hdim : 2 ≤ finrank ℂ E) {p : ℝ}
    (cap : ∀ Z ∈ E, spectralNorm Z ^ 2 ≤ p * frob Z ^ 2)
    (he : ((Fintype.card n : ℝ)+Fintype.card m)*p = 3)
    {X : Matrix n m ℂ} (ex : X ∈ E) (hn : X ≠ 0) :
    (X.rank : ℝ)*p = 1 ∧ Fintype.card n + Fintype.card m = 3*X.rank := by
  have hc := all_cubic E hdim cap he ex
  have ht := trace_rank (P := Xᴴ * X) (by unfold Matrix.IsHermitian; simp) (p * energy X)
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc X Xᴴ, hc, Matrix.mul_smul])
  rw [trace_mul_comm, ← energy_trace, ofReal_re, rank_conjTranspose_mul_self, ← mul_assoc] at ht
  have hs : (X.rank : ℝ)*p = 1 := by
    apply mul_right_cancel₀ (energy_pos hn).ne'
    rw [one_mul, ← ht]
  have hp : p ≠ 0 := by intro e; simp [e] at hs
  have e : (Fintype.card n : ℝ)+Fintype.card m = 3*(X.rank:ℝ) := by
    apply mul_right_cancel₀ hp
    rw [he, mul_assoc, hs, mul_one]
  exact ⟨hs, by exact_mod_cast e⟩

#print axioms Pencil.StageB.constant_rank

/- A common projection selects the centres of the two kinds of blocks.
   The images of this subspace under F and G are the two outer spaces. -/
structure Splitting (F G W : Matrix n n ℂ) : Prop where
  herm : W.IsHermitian
  proj : W * W = W
  flipF : W * F + F * W = F
  flipG : W * G + G * W = G
  isoF : W * (F * F) = W
  isoG : W * (G * G) = W
  orth : W * F * G = 0
  cover : W + F * W * F + G * W * G = 1

theorem split_aux {F G : Matrix n n ℂ}
    (cf : F*F*F = F) (gf : G*G*F + F*G*G = F) (gfg : G*F*G = 0) :
    let W := F*F + G*G - 1
    W * F + F * W = F ∧ W * F * G = 0 ∧ W * (F * F) = G*G*(F*F) ∧
    F * W * F = F*F - W*(F*F) := by
  intro W
  have l : W*F = G*G*F := by
    dsimp only [W]
    rw [Matrix.sub_mul, Matrix.add_mul, cf, Matrix.one_mul, add_sub_cancel_left]
  have r : F*W = F*G*G := by
    dsimp only [W]
    rw [Matrix.mul_sub, Matrix.mul_add, ← Matrix.mul_assoc, cf, Matrix.mul_one,
      add_sub_cancel_left, Matrix.mul_assoc]
  have hf : W*F + F*W = F := by rw [l,r,gf]
  refine ⟨hf, ?_, ?_, ?_⟩
  · rw [l, Matrix.mul_assoc G G F, Matrix.mul_assoc G (G*F), gfg, Matrix.mul_zero]
  · rw [← Matrix.mul_assoc W, l, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc W, eq_sub_of_add_eq' hf, Matrix.sub_mul]

/- The product C of the support projections agrees with W by the trace identity. -/
theorem split_dil {F G : Matrix n n ℂ} (hf : F.IsHermitian) (hg : G.IsHermitian)
    (cf : F*F*F = F) (cg : G*G*G = G) (fgf : F*G*F = 0) (gfg : G*F*G = 0)
    (fg : F*F*G + G*F*F = G) (gf : G*G*F + F*G*G = F)
    (ht : 3*(trace (F*F)).re = 2*Fintype.card n)
    (ht' : 3*(trace (G*G)).re = 2*Fintype.card n) :
    Splitting F G (F*F + G*G - 1) := by
  let W := F*F + G*G - 1
  obtain ⟨ff,o,a,u⟩ := split_aux cf gf gfg
  have tmp := split_aux cg fg fgf
  dsimp only at tmp
  rw [add_comm (G*G) (F*F)] at tmp
  obtain ⟨gg,_,b,v⟩ := tmp
  have wh : W.IsHermitian := by simp [W,Matrix.IsHermitian,hf.eq,hg.eq]
  have eq : G*G*(F*F) = F*F - F*G*G*F := by
    rw [← Matrix.mul_assoc, eq_sub_of_add_eq gf, Matrix.sub_mul]
  have commute_eq : G*G*(F*F) = F*F*(G*G) := by
    have e := congrArg Matrix.conjTranspose eq
    simp only [conjTranspose_mul, conjTranspose_sub, hf.eq, hg.eq, Matrix.mul_assoc] at e
    rw [eq]
    simp only [Matrix.mul_assoc]
    exact e.symm
  let C := G*G*(F*F)
  have hc : C.IsHermitian := by
    simp only [C, IsHermitian, conjTranspose_mul, hf.eq, hg.eq, commute_eq]
  have f2 : F*F*(F*F) = F*F := by rw [← Matrix.mul_assoc,cf]
  have c2 : C*C=C := by
    dsimp only [C]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (F*F) (G*G), ← commute_eq]
    rw [Matrix.mul_assoc (G*G) (F*F), f2, ← Matrix.mul_assoc (G*G), ← Matrix.mul_assoc (G*G) G G, cg]
  have wc : W*C=C := by
    dsimp only [C]
    rw [← Matrix.mul_assoc W, b, ← commute_eq, Matrix.mul_assoc, f2]
  have cw : C*W=C := by
    simpa only [conjTranspose_mul, wh.eq,hc.eq] using congrArg Matrix.conjTranspose wc
  have w2 : W*W = C+C-W := by
    change W * (F*F + G*G - 1) = _
    rw [Matrix.mul_sub, Matrix.mul_add, a, b, ← commute_eq, Matrix.mul_one]
  have tr : 2*trace C = trace (F*F) := by
    have t := congrArg trace eq
    rw [trace_sub, trace_mul_comm (F*G*G) F, ← Matrix.mul_assoc F (F*G), ← Matrix.mul_assoc F F, Matrix.mul_assoc (F*F) G G, ← commute_eq] at t
    change trace C = trace (F*F) - trace C at t
    linear_combination t
  have zero : C-W = 0 := by
    by_contra hn
    have pos := energy_pos hn
    have e := energy_trace (C-W)
    rw [conjTranspose_sub, hc.eq, wh.eq, Matrix.sub_mul, Matrix.mul_sub C C W, Matrix.mul_sub W C W,
        c2, cw, wc, w2, sub_self, zero_sub, trace_neg, trace_sub, trace_sub, trace_add] at e
    have et := congrArg Complex.re e
    have tt := congrArg Complex.re tr
    simp only [W, trace_sub, trace_one, trace_add, sub_re, add_re, neg_re, ofReal_re,
      natCast_re, two_mul] at et tt
    linarith
  have e := sub_eq_zero.mp zero
  have i : W*(F*F) = W := a.trans e
  have j : W*(G*G) = W := b.trans (commute_eq.symm.trans e)
  refine ⟨wh, ?_, ff, gg, i, j, o, ?_⟩
  · change W*W=W
    rw [w2, e, add_sub_cancel_right]
  · change W + F*W*F + G*W*G = 1
    rw [u,v,i,j,add_sub_cancel,← add_sub_assoc]
    exact sub_sub_cancel _ _

omit [DecidableEq n] [DecidableEq m] in
theorem triple (X Y : Matrix n m ℂ) :
    dil X * dil Y * dil X = dil (X*Yᴴ*X) := by
  simp [dil, fromBlocks_multiply, Matrix.mul_assoc]

omit [DecidableEq n] [DecidableEq m] in
theorem polar (X Y : Matrix n m ℂ) :
    dil X * dil X * dil Y + dil Y * dil X * dil X = dil (X*Xᴴ*Y + Y*Xᴴ*X) := by
  simp [dil, fromBlocks_multiply, Matrix.mul_assoc, fromBlocks_add, add_comm]

omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] in
theorem scaled_dil (X : Matrix n m ℂ) (t : ℝ) :
    dil ((t:ℂ) • X) = (t:ℂ) • dil X := by
  ext i j
  cases i <;> cases j <;> simp [dil]

omit [DecidableEq n] [DecidableEq m] in
theorem scale_three (F G H : Matrix n n ℂ) (t p : ℝ) (ht : t*t*p = 1)
    (e : F*G*H = (p:ℂ) • F) :
    ((t:ℂ) • F)*((t:ℂ) • G)*((t:ℂ) • H) = (t:ℂ) • F := by
  simp only [Matrix.smul_mul, Matrix.mul_smul, e, smul_smul]
  congr 1
  have ht' : (t:ℂ)*t*p = 1 := by exact_mod_cast ht
  linear_combination (norm := ring) (t:ℂ) * ht'

theorem splitting (E : Submodule ℂ (Matrix n m ℂ)) (hdim : 2 ≤ finrank ℂ E) {p : ℝ}
    (cap : ∀ Z ∈ E, spectralNorm Z ^ 2 ≤ p * frob Z ^ 2)
    (he : ((Fintype.card n : ℝ)+Fintype.card m)*p = 3) :
    ∃ X ∈ E, ∃ Y ∈ E, energy X = 1 ∧ energy Y = 1 ∧ ip X Y = 0 ∧
      ∃ t : ℝ, 0 < t ∧ t*t*p = 1 ∧
      let F := dil ((t:ℂ) • X)
      let G := dil ((t:ℂ) • Y)
      Splitting F G (F*F + G*G - 1) := by
  classical
  obtain ⟨_,_,_,X,ex,Y,ey,hx,hy,ho,cx,xy,cy,yx⟩ := stageB E hdim p cap he
  obtain ⟨a,b⟩ := mixed E hdim cap he ex ey hx hy ho
  have hp : 0 < p := by
    by_contra! h'
    have := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ (Fintype.card n : ℝ)+Fintype.card m by positivity) h'
    linarith
  let t := (Real.sqrt p)⁻¹
  have ht : t*t*p = 1 := by
    dsimp only [t]
    rw [← mul_inv, Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  refine ⟨X,ex,Y,ey,hx,hy,ho,t,by dsimp only [t]; positivity,ht,?_⟩
  have pol (U V : Matrix n m ℂ) (h : U*Uᴴ*V + V*Uᴴ*U = (p:ℂ) • V) :
      let F := dil ((t:ℂ) • U)
      let G := dil ((t:ℂ) • V)
      F*F*G + G*F*F = G := by
    simp only [scaled_dil, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, polar, h, smul_smul]
    congr 1
    have ht' : (t:ℂ)*t*p = 1 := by exact_mod_cast ht
    linear_combination (norm := ring) (t:ℂ) * ht'
  have tr (U : Matrix n m ℂ) (h : energy U = 1) :
      let F := dil ((t:ℂ) • U)
      3 * (trace (F*F)).re = 2*Fintype.card (n ⊕ m) := by
    intro F
    have hh := energy_trace F
    have hf : F.IsHermitian := dil_herm _
    rw [hf.eq] at hh
    rw [← hh, ofReal_re, energy_dil, energy_smul, normSq_ofReal, h, Fintype.card_sum,Nat.cast_add]
    apply mul_right_cancel₀ hp.ne'
    linear_combination 6 * ht - 2 * he
  apply split_dil (dil_herm _) (dil_herm _) _ _ _ _ (pol X Y a) (pol Y X b) (tr X hx) (tr Y hy)
  · rw [scaled_dil]
    exact scale_three _ _ _ t p ht (by rw [triple,cx,scaled_dil])
  · rw [scaled_dil]
    exact scale_three _ _ _ t p ht (by rw [triple,cy,scaled_dil])
  · simp only [scaled_dil, Matrix.smul_mul, Matrix.mul_smul, triple, xy]
    simp [dil]
  · simp only [scaled_dil, Matrix.smul_mul, Matrix.mul_smul, triple, yx]
    simp [dil]

#print axioms Pencil.StageB.splitting

open scoped Classical in
theorem frame {P : Matrix n n ℂ} (h : P.IsHermitian) (hp : P*P=P) :
    ∃ (q : n → Prop) (L : Matrix n (Subtype q) ℂ), Lᴴ * L = 1 ∧ L * Lᴴ = P := by
  obtain ⟨U,d,hu,hv,hd⟩ := spectral h
  change Uᴴ * P * U = D d at hd
  have hh : D d * D d = D d := by
    rw [← hd]
    have e (V : Matrix n n ℂ) : U * (Uᴴ * V) = V := by rw [← Matrix.mul_assoc, hv, Matrix.one_mul]
    simp only [Matrix.mul_assoc, e]
    rw [← Matrix.mul_assoc P P, hp]
  let q := fun i => d i ≠ 0
  letI : DecidablePred q := fun i => Classical.propDecidable (q i)
  let L : Matrix n (Subtype q) ℂ := fun i j => U i j
  refine ⟨q,L,?_,?_⟩
  · ext i j
    change (Uᴴ * U) i.val j.val = _
    rw [hu]
    simp [Matrix.one_apply, Subtype.ext_iff]
  have e (i : Subtype q) : d i = 1 := by
    have ee := congrArg (fun Z : Matrix n n ℂ => Z i i) hh
    simp [D, Matrix.diagonal_mul_diagonal] at ee
    have eq : d i * d i = d i := ofReal_injective (by simpa using ee)
    apply mul_right_cancel₀ (show d i ≠ 0 from i.property)
    rw [eq,one_mul]
  have z (i : {i // ¬ q i}) : d i = 0 := not_ne_iff.mp i.property
  have undo : U * D d * Uᴴ = P := by
    rw [← hd, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hv, Matrix.one_mul,
        Matrix.mul_assoc, hv, Matrix.mul_one]
  rw [← undo]
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Fintype.sum_subtype_add_sum_subtype q
    (fun k => (U * D d) i k * Uᴴ k j)]
  simp [D, Matrix.mul_diagonal, e, z, L]

variable {r s : Type} [Fintype r] [Fintype s] [DecidableEq r] [DecidableEq s]

omit [DecidableEq n] in
theorem center_zero {F W : Matrix n n ℂ} {T : Matrix n r ℂ} (ht : Tᴴ*T=1)
    (hw : T*Tᴴ=W) (h : W*F + F*W = F) : Tᴴ*F*T=0 := by
  have l : Tᴴ*W=Tᴴ := by rw [← hw, ← Matrix.mul_assoc, ht, Matrix.one_mul]
  have v : W*T=T := by rw [← hw, Matrix.mul_assoc, ht, Matrix.mul_one]
  have e := congrArg (fun Z => Tᴴ*Z*T) h
  dsimp only at e
  rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc Tᴴ W, l,
    ← Matrix.mul_assoc Tᴴ F, Matrix.mul_assoc _ W T, v] at e
  exact add_left_cancel (e.trans (add_zero _).symm)

/- The three column groups form one orthonormal basis. Empty groups are permitted. -/
structure Ortho3 (L : Matrix n r ℂ) (U V : Matrix n s ℂ) : Prop where
  center : Lᴴ*L = 1
  first : Uᴴ*U = 1
  second : Vᴴ*V = 1
  left : Lᴴ*U = 0
  right : Lᴴ*V = 0
  pair : Uᴴ*V = 0
  full : L*Lᴴ + U*Uᴴ + V*Vᴴ = 1

/- L indexes row blocks and R indexes column blocks. The same two coefficients
   multiply the first and second slice in every block. -/
structure Blocks (X Y : Matrix n m ℂ) (L : Matrix n r ℂ) (R : Matrix m s ℂ) : Prop where
  rows : Ortho3 L (X*R) (Y*R)
  cols : Ortho3 R (Xᴴ*L) (Yᴴ*L)
  first : X = L*(Xᴴ*L)ᴴ + (X*R)*Rᴴ
  second : Y = L*(Yᴴ*L)ᴴ + (Y*R)*Rᴴ

theorem blocks_of_split {X Y : Matrix n m ℂ} {L : Matrix n r ℂ} {R : Matrix m s ℂ}
    (hl : Lᴴ*L = 1) (hr : Rᴴ*R = 1)
    (h : Splitting (dil X) (dil Y) (fromBlocks (L*Lᴴ) 0 0 (R*Rᴴ))) :
    Blocks X Y L R := by
  let T : Matrix (n ⊕ m) (r ⊕ s) ℂ := fromBlocks L 0 0 R
  let W : Matrix (n ⊕ m) (n ⊕ m) ℂ := fromBlocks (L*Lᴴ) 0 0 (R*Rᴴ)
  have ht : Tᴴ*T=1 := by simp [T,fromBlocks_conjTranspose,fromBlocks_multiply,hl,hr]
  have hw : T*Tᴴ=W := by simp [T,W,fromBlocks_conjTranspose,fromBlocks_multiply]
  have l : Tᴴ*W=Tᴴ := by rw [← hw, ← Matrix.mul_assoc, ht, Matrix.one_mul]
  have pair : Tᴴ*dil X*dil Y*T=0 := by
    rw [← l, Matrix.mul_assoc Tᴴ W, Matrix.mul_assoc Tᴴ _ (dil Y), h.orth,
      Matrix.mul_zero, Matrix.zero_mul]
  have iso (Z : Matrix n m ℂ) (e : W*(dil Z*dil Z)=W) :
      Tᴴ*dil Z*dil Z*T=1 := by
    rw [← l, Matrix.mul_assoc Tᴴ W, Matrix.mul_assoc Tᴴ _ (dil Z),
      Matrix.mul_assoc W, e, l, ht]
  have a := iso X h.isoF
  have b := iso Y h.isoG
  have c := center_zero ht hw h.flipF
  have d := center_zero ht hw h.flipG
  have f := h.flipF
  have g := h.flipG
  have v := h.cover
  rw [← fromBlocks_one] at a b v
  rw [← fromBlocks_zero] at c d pair
  simp only [T, dil, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_add,
    conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    fromBlocks_inj, Matrix.mul_assoc] at a b c d pair f g v
  refine ⟨⟨hl,?_,?_,c.2.1,d.2.1,?_,?_⟩,⟨hr,?_,?_,c.2.2.1,d.2.2.1,?_,?_⟩,?_,?_⟩
  all_goals simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  · exact a.2.2.2
  · exact b.2.2.2
  · exact pair.2.2.2
  · exact v.1
  · exact a.1
  · exact b.1
  · exact pair.1
  · exact v.2.2.2
  · exact f.2.1.symm
  · exact g.2.1.symm

open scoped Classical in
theorem extract_blocks {X Y : Matrix n m ℂ}
    (h : Splitting (dil X) (dil Y) (dil X*dil X + dil Y*dil Y - 1)) :
    ∃ (q : n → Prop) (u : m → Prop) (L : Matrix n (Subtype q) ℂ)
      (R : Matrix m (Subtype u) ℂ), Blocks X Y L R := by
  let A := X*Xᴴ + Y*Yᴴ - 1
  let B := Xᴴ*X + Yᴴ*Y - 1
  have e : dil X*dil X + dil Y*dil Y - 1 = fromBlocks A 0 0 B := by
    rw [← fromBlocks_one]
    simp only [dil, fromBlocks_multiply, fromBlocks_add, Matrix.zero_mul, Matrix.mul_zero,
      add_zero, zero_add]
    ext i j
    cases i <;> cases j <;> simp [A,B,Matrix.one_apply]
  rw [e] at h
  have hp := h.proj
  simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    fromBlocks_inj] at hp
  obtain ⟨q,L,hl,el⟩ := frame (P := A) (by simp [A, IsHermitian]) hp.1
  obtain ⟨u,R,hr,er⟩ := frame (P := B) (by simp [B, IsHermitian]) hp.2.2.2
  rw [← el,← er] at h
  exact ⟨q,u,L,R,blocks_of_split hl hr h⟩

omit [DecidableEq n] [DecidableEq m] in
theorem spans (E : Submodule ℂ (Matrix n m ℂ)) (hdim : finrank ℂ E = 2)
    {X Y : Matrix n m ℂ} (ex : X ∈ E) (ey : Y ∈ E)
    (hx : energy X = 1) (hy : energy Y = 1) (ho : ip X Y = 0) :
    ∀ Z, Z ∈ E ↔ ∃ z w : ℂ, Z = z • X + w • Y := by
  have hn : X ≠ 0 := by intro e; simp [e,energy] at hx
  let U := Submodule.span ℂ {X}
  let V := Submodule.span ℂ {Y}
  have lt : U < U ⊔ V := by
    refine lt_of_le_not_le le_sup_left ?_
    intro h
    have mem : Y ∈ U := (Submodule.span_singleton_le_iff_mem _ _).mp (le_sup_right.trans h)
    obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp mem
    rw [← hz, ip_smul, ip_self, hx] at ho
    simp at ho
    simp [← hz, ho, energy] at hy
  have le : U ⊔ V ≤ E := sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr ex)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr ey)
  have he : U ⊔ V = E := by
    by_contra ht
    have a := Submodule.finrank_lt_finrank_of_lt lt
    have b := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le ht)
    have c : finrank ℂ U = 1 := finrank_span_singleton hn
    omega
  intro Z
  constructor
  · rw [← he]
    intro h
    obtain ⟨A,ha,B,hb,e⟩ := Submodule.mem_sup.mp h
    obtain ⟨z,rfl⟩ := Submodule.mem_span_singleton.mp ha
    obtain ⟨w,rfl⟩ := Submodule.mem_span_singleton.mp hb
    exact ⟨z,w,e.symm⟩
  · rintro ⟨z,w,rfl⟩
    exact E.add_mem (E.smul_mem z ex) (E.smul_mem w ey)

open scoped Classical in
theorem normal_form (E : Submodule ℂ (Matrix n m ℂ)) (hdim : finrank ℂ E = 2) {p : ℝ}
    (cap : ∀ Z ∈ E, spectralNorm Z ^ 2 ≤ p * frob Z ^ 2)
    (he : ((Fintype.card n : ℝ)+Fintype.card m)*p = 3) :
    ∃ (X Y : Matrix n m ℂ) (q : n → Prop) (u : m → Prop)
      (L : Matrix n (Subtype q) ℂ) (R : Matrix m (Subtype u) ℂ),
      Blocks X Y L R ∧ (∀ Z, Z ∈ E ↔ ∃ z w : ℂ, Z = z • X + w • Y) := by
  obtain ⟨X,ex,Y,ey,hx,hy,ho,t,ht,_,h⟩ := splitting E hdim.ge cap he
  obtain ⟨q,u,L,R,hb⟩ := extract_blocks h
  refine ⟨_,_,q,u,L,R,hb,?_⟩
  have hn : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  intro Z
  rw [spans E hdim ex ey hx hy ho Z]
  constructor
  · rintro ⟨z,w,rfl⟩
    exact ⟨z/t,w/t,by rw [smul_smul,smul_smul,div_mul_cancel₀ _ hn,div_mul_cancel₀ _ hn]⟩
  · rintro ⟨z,w,rfl⟩
    exact ⟨z*t,w*t,by rw [smul_smul,smul_smul]⟩

#print axioms Pencil.StageB.normal_form

theorem Ortho3.size {L : Matrix n r ℂ} {U V : Matrix n s ℂ}
    (h : Ortho3 L U V) : Fintype.card n = Fintype.card r + 2 * Fintype.card s := by
  have e := congrArg trace h.full
  rw [trace_add,trace_add,trace_mul_comm L,trace_mul_comm U,trace_mul_comm V,
      h.center,h.first,h.second,trace_one,trace_one,trace_one] at e
  have a : Fintype.card r + Fintype.card s + Fintype.card s = Fintype.card n := by
    exact_mod_cast e
  omega

theorem Ortho3.linear {L : Matrix n r ℂ} {U V : Matrix n s ℂ}
    (h : Ortho3 L U V) (z w : ℂ) :
    let T := z • U + w • V
    Lᴴ*T = 0 ∧ Tᴴ*T = ((normSq z + normSq w : ℝ):ℂ) • (1 : Matrix s s ℂ) := by
  have e : Vᴴ*U = 0 := by
    simpa using congrArg Matrix.conjTranspose h.pair
  simp only [Matrix.mul_add, Matrix.add_mul, conjTranspose_add, conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, h.left, h.right, h.first, h.second, h.pair, e,
    smul_zero, zero_add, add_zero, smul_smul, Complex.star_def, mul_comm (conj z) z,
    mul_comm (conj w) w, Complex.mul_conj, ofReal_add, add_smul, and_self]

open scoped Matrix.L2OpNorm in
omit [DecidableEq n] in
theorem op_cubic {Z : Matrix n m ℂ} {q : ℝ} (hq : 0 ≤ q)
    (hc : Z*Zᴴ*Z = (q:ℂ) • Z) : spectralNorm Z ^ 2 ≤ q := by
  let P := Zᴴ*Z
  have h : Pᴴ * P = (q:ℂ) • P := by
    dsimp only [P]
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc Z Zᴴ,hc,Matrix.mul_smul]
  have e := congrArg norm h
  rw [l2_opNorm_conjTranspose_mul_self, norm_smul, Complex.norm_real,Real.norm_eq_abs,
    _root_.abs_of_nonneg hq] at e
  have hle : ‖P‖ ≤ q := by
    rcases (norm_nonneg P).eq_or_lt with hz|hz
    · exact hz ▸ hq
    · exact le_of_mul_le_mul_right e.le hz
  simpa only [P,l2_opNorm_conjTranspose_mul_self,spectralNorm,pow_two] using hle

omit [DecidableEq n] in
/- For the converse, compute the cubic identity and the Frobenius energy directly. -/
theorem block_norms {L : Matrix n r ℂ} {B : Matrix n s ℂ}
    {R : Matrix m s ℂ} {A : Matrix m r ℂ} {q : ℝ} (hq : 0 ≤ q)
    (hl : Lᴴ*L=1) (hr : Rᴴ*R=1) (hb : Lᴴ*B=0) (ha : Rᴴ*A=0)
    (eb : Bᴴ*B=(q:ℂ) • (1 : Matrix s s ℂ)) (ea : Aᴴ*A=(q:ℂ) • (1 : Matrix r r ℂ)) :
    let Z := L*Aᴴ + B*Rᴴ
    spectralNorm Z ^ 2 ≤ q ∧ energy Z = q*(Fintype.card r + (Fintype.card s:ℝ)) := by
  intro Z
  have ha' : Aᴴ*R=0 := by simpa using congrArg Matrix.conjTranspose ha
  have hb' : Bᴴ*L=0 := by simpa using congrArg Matrix.conjTranspose hb
  have e : Z*Zᴴ = (q:ℂ) • (L*Lᴴ) + B*Bᴴ := by
    dsimp only [Z]
    simp only [conjTranspose_add,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Aᴴ A, ← Matrix.mul_assoc Rᴴ A, ← Matrix.mul_assoc Aᴴ R,
      ← Matrix.mul_assoc Rᴴ R, ha,ha',ea,hr]
    simp [Matrix.smul_mul, Matrix.mul_smul]
  constructor
  · apply op_cubic hq
    rw [e]
    dsimp only [Z]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Lᴴ L, ← Matrix.mul_assoc Bᴴ L, ← Matrix.mul_assoc Lᴴ B,
      ← Matrix.mul_assoc Bᴴ B, hl,hb',hb,eb]
    simp [Matrix.smul_mul, Matrix.mul_smul, smul_add]
  · apply ofReal_injective
    rw [energy_trace,e,trace_add,trace_smul,trace_mul_comm L,trace_mul_comm B,
      hl,eb,trace_smul,trace_one,trace_one]
    simp [mul_add]

theorem Blocks.bound {X Y : Matrix n m ℂ} {L : Matrix n r ℂ} {R : Matrix m s ℂ}
    (h : Blocks X Y L R) (z w : ℂ) :
    ((Fintype.card n : ℝ)+Fintype.card m) * spectralNorm (z • X + w • Y) ^ 2 ≤
      3 * frob (z • X + w • Y) ^ 2 := by
  obtain ⟨hb,eb⟩ := h.rows.linear z w
  obtain ⟨ha,ea⟩ := h.cols.linear (conj z) (conj w)
  rw [normSq_conj,normSq_conj] at ea
  have hh := block_norms (add_nonneg (normSq_nonneg z) (normSq_nonneg w))
    h.rows.center h.cols.center hb ha eb ea
  have e : L*(conj z • (Xᴴ*L) + conj w • (Yᴴ*L))ᴴ + (z • (X*R) + w • (Y*R))*Rᴴ =
      z • X + w • Y := by
    simp only [conjTranspose_add, conjTranspose_smul, Complex.star_def, conj_conj,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [add_add_add_comm, ← smul_add, ← smul_add, ← h.first, ← h.second]
  dsimp only at hh
  rw [e] at hh
  rw [frob_sq, hh.2, h.rows.size, h.cols.size]
  push_cast
  apply le_trans (mul_le_mul_of_nonneg_left hh.1 (by positivity))
  exact le_of_eq (by ring)

open scoped Classical in
theorem equality_iff (E : Submodule ℂ (Matrix n m ℂ)) (hdim : finrank ℂ E = 2) {p : ℝ}
    (he : ((Fintype.card n : ℝ)+Fintype.card m)*p = 3) :
    (∀ Z ∈ E, spectralNorm Z ^ 2 ≤ p * frob Z ^ 2) ↔
    ∃ (X Y : Matrix n m ℂ) (q : n → Prop) (u : m → Prop)
      (L : Matrix n (Subtype q) ℂ) (R : Matrix m (Subtype u) ℂ),
      Blocks X Y L R ∧ (∀ Z, Z ∈ E ↔ ∃ z w : ℂ, Z = z • X + w • Y) := by
  refine ⟨fun cap => normal_form E hdim cap he, ?_⟩
  rintro ⟨X,Y,q,u,L,R,h,hs⟩ Z hz
  obtain ⟨z,w,rfl⟩ := (hs Z).mp hz
  have hn : 0 < (Fintype.card n : ℝ)+Fintype.card m := by
    refine lt_of_le_of_ne (by positivity) ?_
    intro e
    rw [← e,zero_mul] at he
    norm_num at he
  apply le_of_mul_le_mul_left _ hn
  rw [← mul_assoc,he]
  exact h.bound z w

#print axioms Pencil.StageB.equality_iff

end Pencil.StageB

