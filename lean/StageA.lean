import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/- Stage A. The main entry points are stageA and attained at the end of the file.
The argument uses Hermitian dilation and an imaginary shift and has no dependency
on the conditional trace certificates in Pencil.lean. -/
noncomputable section
namespace Pencil.StageA
open Matrix Finset Complex
open scoped Matrix ComplexConjugate
variable {n m : Type} [Fintype n] [Fintype m]


def mass (u : n → ℂ) : ℝ := ∑ i, normSq (u i)
def entry (X : Matrix n m ℂ) (u : n → ℂ) (v : m → ℂ) : ℂ :=
  ∑ i, ∑ j, conj (u i) * X i j * v j
def energy (X : Matrix n m ℂ) : ℝ := ∑ i, ∑ j, normSq (X i j)
def Test (X Y : Matrix n m ℂ) (p : ℝ) : Prop :=
  ∀ u v, normSq (entry X u v) + normSq (entry Y u v) ≤ p * mass u * mass v

theorem mass_pos (u : n → ℂ) : 0 ≤ mass u :=
  sum_nonneg fun _ _ => normSq_nonneg _

theorem test_add {a b c d : ℂ} {p x y s t : ℝ}
    (hp : 0 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : normSq a + normSq b ≤ p*x*t)
    (k : normSq c + normSq d ≤ p*y*s) :
    normSq (a+c) + normSq (b+d) ≤ p*(x+y)*(s+t) := by
  let r := (a*conj c + b*conj d).re
  have hr : r^2 ≤ (normSq a+normSq b)*(normSq c+normSq d) := by
    have e : (normSq a+normSq b)*(normSq c+normSq d) =
        normSq (a*conj c+b*conj d) + normSq (a*d-b*c) := by
      simp only [normSq_apply, mul_re, mul_im, add_re, add_im, sub_re, sub_im, conj_re, conj_im]
      ring
    rw [e]
    exact le_trans (by rw [normSq_apply, pow_two]; exact le_add_of_nonneg_right (mul_self_nonneg _))
      (le_add_of_nonneg_right (normSq_nonneg _))
  have hr' := hr.trans (mul_le_mul h k (add_nonneg (normSq_nonneg _) (normSq_nonneg _))
    (mul_nonneg (mul_nonneg hp hx) ht))
  have hcross : 2*r ≤ p*x*s+p*y*t := by
    by_contra! hbad
    have h₀ := add_nonneg (mul_nonneg (mul_nonneg hp hx) hs) (mul_nonneg (mul_nonneg hp hy) ht)
    have h₁ := mul_pos (sub_pos.mpr hbad) (show 0 < 2*r+(p*x*s+p*y*t) by linarith)
    nlinarith only [h₁, hr', sq_nonneg (p*x*s-p*y*t)]
  have he : normSq (a+c)+normSq (b+d) =
      normSq a+normSq b+(normSq c+normSq d)+2*r := by
    simp only [r, normSq_apply, mul_re, add_re, add_im, conj_re, conj_im]
    ring
  rw [he]
  linarith


/- Pass from the two rectangular slices to a pair of Hermitian matrices. -/
def dil (X : Matrix n m ℂ) : Matrix (n ⊕ m) (n ⊕ m) ℂ :=
  fromBlocks 0 X Xᴴ 0

omit [Fintype n] [Fintype m] in
theorem dil_herm (X : Matrix n m ℂ) : (dil X).IsHermitian := by
  simp [IsHermitian, dil, fromBlocks_conjTranspose]

theorem mass_sum (u : n ⊕ m → ℂ) :
    mass u = mass (u ∘ Sum.inl) + mass (u ∘ Sum.inr) := by
  simp [mass, Fintype.sum_sum_type]

theorem entry_dil (X : Matrix n m ℂ) (u v : n ⊕ m → ℂ) :
    entry (dil X) u v = entry X (u ∘ Sum.inl) (v ∘ Sum.inr) +
      conj (entry X (v ∘ Sum.inl) (u ∘ Sum.inr)) := by
  simp [entry, dil, Fintype.sum_sum_type, map_sum, Complex.star_def]
  rw [sum_comm (s := (univ : Finset m))]
  congr 1
  funext i
  apply sum_congr rfl
  intro j _
  ring

theorem test_dil {X Y : Matrix n m ℂ} {p : ℝ} (h : Test X Y p) (hp : 0 ≤ p) :
    Test (dil X) (dil Y) p := by
  intro u v
  rw [entry_dil, entry_dil, mass_sum, mass_sum]
  apply test_add hp (mass_pos _) (mass_pos _) (mass_pos _) (mass_pos _) (h _ _)
  rw [normSq_conj, normSq_conj, mul_right_comm p]
  exact h _ _

theorem energy_dil (X : Matrix n m ℂ) : energy (dil X) = 2*energy X := by
  simp [energy, dil, Fintype.sum_sum_type, Complex.star_def]
  rw [sum_comm (s := (univ : Finset m))]
  ring

theorem entry_mat (X : Matrix n m ℂ) (u : n → ℂ) (v : m → ℂ) :
    entry X u v = star u ⬝ᵥ X *ᵥ v := by
  simp only [entry, dotProduct, mulVec, Pi.star_apply, Complex.star_def, mul_sum, mul_assoc]

theorem entry_move (X U : Matrix n n ℂ) (u v : n → ℂ) :
    entry (Uᴴ * X * U) u v = entry X (U *ᵥ u) (U *ᵥ v) := by
  rw [entry_mat, entry_mat, star_mulVec, mulVec_mulVec, ← dotProduct_mulVec,
    mulVec_mulVec, Matrix.mul_assoc]

theorem mass_dot (u : n → ℂ) : star u ⬝ᵥ u = (mass u : ℂ) := by
  simp [mass, dotProduct, Complex.star_def, ← Complex.mul_conj, mul_comm]

variable [DecidableEq n]
theorem mass_move (U : Matrix n n ℂ) (hu : Uᴴ * U = 1) (u : n → ℂ) :
    mass (U *ᵥ u) = mass u := by
  apply Complex.ofReal_injective
  rw [← mass_dot, ← mass_dot, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hu, one_mulVec]

omit [DecidableEq n] in
theorem energy_trace (X : Matrix n m ℂ) : (energy X : ℂ) = trace (X * Xᴴ) := by
  simp [energy, trace, Matrix.mul_apply, Complex.star_def, Complex.mul_conj]

theorem energy_move (X U : Matrix n n ℂ) (hu : U * Uᴴ = 1) :
    energy (Uᴴ * X * U) = energy X := by
  apply Complex.ofReal_injective
  rw [energy_trace, energy_trace, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, hu,
    Matrix.one_mul, Matrix.mul_assoc, trace_mul_comm Uᴴ]
  simp only [Matrix.mul_assoc, hu, Matrix.mul_one]


omit [DecidableEq n] in
theorem column_entry (X U : Matrix n n ℂ) (i : n) :
    (Uᴴ * X * U) i i = entry X (fun j => U j i) (fun j => U j i) := by
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def, entry, mul_sum, mul_assoc]

theorem column_unit (U : Matrix n n ℂ) (hu : Uᴴ * U = 1) (i : n) :
    mass (fun j => U j i) = 1 := by
  apply Complex.ofReal_injective
  rw [← mass_dot]
  change (Uᴴ * U) i i = _
  simp [hu]

/- The imaginary shift gives a strictly positive denominator even at zero eigenvalues. -/
def shift (d e : ℝ) : ℂ := d + e * I
def wt (d e : ℝ) : ℝ := d^2 + e^2
def A (d : n → ℝ) (e : ℝ) : Matrix n n ℂ := diagonal (fun i => (wt (d i) e : ℂ))
def M (d : n → ℝ) (e : ℝ) (G : Matrix n n ℂ) : Matrix n n ℂ :=
  G * diagonal (fun i => shift (d i) e)

theorem shift_sq (d e : ℝ) : normSq (shift d e) = wt d e := by
  simp [shift, wt, normSq_apply, pow_two]

theorem scalars {α p e t : ℝ} {x y : ℂ} (ha : 0 < α)
    (hx : x.re = α-e^2) (h : normSq x + normSq y ≤ p*α) :
    2*t*y.re-t^2*α ≤ p+2*e^2-α ∧ 2*t*y.im-t^2*α ≤ p+2*e^2-α := by
  rw [normSq_apply, normSq_apply, hx] at h
  constructor
  · apply le_of_mul_le_mul_right _ ha
    nlinarith only [h, sq_nonneg (t*α-y.re), sq_nonneg y.im, sq_nonneg (e^2)]
  · apply le_of_mul_le_mul_right _ ha
    nlinarith only [h, sq_nonneg (t*α-y.im), sq_nonneg y.re, sq_nonneg (e^2)]

/- Test against v = (diag d + i e) u. The two estimates will be summed in different bases. -/
theorem shifted {d : n → ℝ} {G : Matrix n n ℂ} {p : ℝ}
    (h : Test (diagonal (fun i => (d i : ℂ))) G p)
    (e : ℝ) (he : 0 < e) (u : n → ℂ) (hu : mass u = 1) (t : ℝ) :
    let α := (entry (A d e) u u).re
    let y := entry (M d e G) u u
    2*t*y.re-t^2*α ≤ p+2*e^2-α ∧ 2*t*y.im-t^2*α ≤ p+2*e^2-α := by
  let v := fun i => shift (d i) e * u i
  have E (f : n → ℂ) (w : n → ℂ) :
      entry (diagonal f) u w = ∑ i, conj (u i) * f i * w i := by
    simp [entry, diagonal_apply]
  have hA : (entry (A d e) u u).re = mass v := by
    unfold A
    rw [E, re_sum]
    apply sum_congr rfl
    intro i _
    rw [show conj (u i) * (wt (d i) e : ℂ) * u i =
        (u i * conj (u i)) * (wt (d i) e : ℂ) by ring, Complex.mul_conj]
    simp [v, shift_sq, mul_comm]
  have hM : entry (M d e G) u u = entry G u v := by
    simp [M, entry, v, Matrix.mul_diagonal, mul_assoc]
  have hx : (entry (diagonal (fun i => (d i : ℂ))) u v).re = mass v-e^2 := by
    rw [E, re_sum, ← mul_one (e^2), ← hu]
    simp only [mass, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [v, normSq_mul, shift_sq, wt, shift, mul_re, mul_im, add_re, add_im,
      ofReal_re, ofReal_im, conj_re, conj_im, I_re, I_im, normSq_apply]
    ring
  have hv : 0 < mass v := by
    have hl : e^2 * mass u ≤ mass v := by
      unfold mass
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      simp only [v, normSq_mul, shift_sq, wt]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (normSq_nonneg _)
    rw [hu, mul_one] at hl
    exact lt_of_lt_of_le (pow_pos he _) hl
  have hh := h u v
  rw [hu, mul_one] at hh
  dsimp only
  rw [hA, hM]
  exact scalars hv hx hh


theorem spectral {H : Matrix n n ℂ} (h : H.IsHermitian) :
    ∃ (U : Matrix n n ℂ) (d : n → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      Uᴴ * H * U = diagonal (fun i => (d i : ℂ)) := by
  exact ⟨h.eigenvectorUnitary, h.eigenvalues, mem_unitaryGroup_iff'.mp h.eigenvectorUnitary.2,
    mem_unitaryGroup_iff.mp h.eigenvectorUnitary.2, h.star_mul_self_mul_eq_diagonal⟩

theorem tr_basis (U : Matrix n n ℂ) (hu : U * Uᴴ = 1) (Z : Matrix n n ℂ) :
    trace Z = ∑ i, (Uᴴ * Z * U) i i := by
  change _ = trace (Uᴴ * Z * U)
  rw [trace_mul_cycle, hu, Matrix.one_mul]

theorem tr_eig (L U : Matrix n n ℂ) (d : n → ℝ) (hu : U * Uᴴ = 1)
    (hd : Uᴴ * L * U = diagonal (fun i => (d i : ℂ))) (Z : Matrix n n ℂ) :
    trace (Z * L) = ∑ i, (Uᴴ * Z * U) i i * (d i : ℂ) ∧
    trace (L * Z * L) = ∑ i, (Uᴴ * Z * U) i i * (d i : ℂ)^2 := by
  have prod (W V : Matrix n n ℂ) :
      Uᴴ * (W * V) * U = Uᴴ * W * U * (Uᴴ * V * U) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, hu, Matrix.one_mul]
  constructor
  · rw [tr_basis U hu, prod, hd]
    simp only [Matrix.mul_diagonal]
  · rw [tr_basis U hu, prod, prod, hd]
    apply sum_congr rfl
    intro i _
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring

/- Diagonalize the Hermitian test matrix L and collect the two real trace inequalities. -/
theorem variational {d : n → ℝ} {G : Matrix n n ℂ} {p : ℝ}
    (h : Test (diagonal (fun i => (d i : ℂ))) G p)
    (e : ℝ) (he : 0 < e) (L : Matrix n n ℂ) (hL : L.IsHermitian) :
    let a := A d e
    let m := M d e G
    let rhs := (Fintype.card n : ℝ)*(p+2*e^2)-(trace a).re
    2*(trace (m * L)).re - (trace (L * a * L)).re ≤ rhs ∧
    2*(trace (m * L)).im - (trace (L * a * L)).re ≤ rhs := by
  obtain ⟨U,t,h₁,h₂,ht⟩ := spectral hL
  dsimp only
  rw [(tr_eig L U t h₂ ht (M d e G)).1, (tr_eig L U t h₂ ht (A d e)).2,
    tr_basis U h₂ (A d e)]
  have hs (i : n) := shifted h e he (fun j => U j i) (column_unit U h₁ i) (t i)
  have hc : (Fintype.card n : ℝ)*(p+2*e^2) = ∑ _i : n, (p+2*e^2) := by
    rw [sum_const, card_univ, nsmul_eq_mul]
  simp only [hc, re_sum, im_sum, mul_sum, ← sum_sub_distrib]
  constructor
  · apply sum_le_sum
    intro i _
    simp only [column_entry, mul_re, ofReal_re, ofReal_im, ← ofReal_pow, mul_zero, sub_zero]
    linarith only [(hs i).1]
  · apply sum_le_sum
    intro i _
    simp only [column_entry, mul_re, mul_im, ofReal_re, ofReal_im, ← ofReal_pow,
      mul_zero, sub_zero, zero_add]
    linarith only [(hs i).2]


def R (C : Matrix n n ℂ) := C + Cᴴ
def J (C : Matrix n n ℂ) := I • (Cᴴ - C)

omit [Fintype n] [DecidableEq n] in
theorem hR (C : Matrix n n ℂ) : (R C).IsHermitian := by
  simp [R, IsHermitian, add_comm]

omit [Fintype n] [DecidableEq n] in
theorem hJ (C : Matrix n n ℂ) : (J C).IsHermitian := by
  simp [J, IsHermitian, Complex.star_def, neg_smul, ← smul_neg]

-- Contribution from one ordered pair in the two trace inequalities.
theorem gain (x y : ℂ) (a b w : ℝ) (hp : 0 < a+b)
    (hx : normSq x = w*b) (hy : normSq y = w*a) :
    let z := x / ((a+b : ℝ) : ℂ)
    let v := y / ((a+b : ℝ) : ℂ)
    let l := v + conj z
    let k := I * (conj z - v)
    2*(x*l).re-b*normSq l + (2*(x*k).im-b*normSq k) = 2*w*b/(a+b) := by
  let c : ℂ := ((a+b : ℝ) : ℂ)
  have hc : normSq c = (a+b)*(a+b) := normSq_ofReal _
  have g (z v : ℂ) : (x*(v+conj z)).re + (x*(I*(conj z-v))).im =
      2*(x*conj z).re := by
    simp only [mul_re, mul_im, add_re, add_im, I_re, I_im, sub_re, sub_im]
    ring
  have f (z v : ℂ) : normSq (v+conj z) + normSq (I*(conj z-v)) =
      2*(normSq v + normSq z) := by
    rw [normSq_mul, normSq_I, one_mul, ← normSq_neg (conj z-v), neg_sub,
      normSq_add, normSq_sub, normSq_conj]
    ring
  have h : (x * conj (x / c)).re = w*b/(a+b) := by
    rw [map_div₀, ← mul_div_assoc, Complex.mul_conj, hx]
    simp only [c, Complex.conj_ofReal, ← ofReal_div, ofReal_re]
  dsimp only
  change 2*(x*(y/c+conj (x/c))).re - b*normSq (y/c+conj (x/c)) +
    (2*(x*(I*(conj (x/c)-y/c))).im-b*normSq (I*(conj (x/c)-y/c))) = _
  have t := f (x/c) (y/c)
  rw [normSq_div, normSq_div, hc, hx, hy] at t
  have e : w*a/((a+b)*(a+b))+ w*b/((a+b)*(a+b)) = w/(a+b) := by
    field_simp [hp.ne']
    ring
  rw [e] at t
  have o := g (x/c) (y/c)
  rw [h] at o
  rw [show 2*w*b/(a+b) = 2*(w*b/(a+b)) by ring]
  linear_combination 2*o - b*t


theorem cost (d : n → ℝ) (e : ℝ) {L : Matrix n n ℂ} (hL : L.IsHermitian) :
    (trace (L * A d e * L)).re = ∑ i, ∑ j, wt (d j) e * normSq (L j i) := by
  simp only [trace, diag_apply, re_sum]
  apply sum_congr rfl
  intro i _
  rw [Matrix.mul_apply, re_sum]
  apply sum_congr rfl
  intro j _
  unfold A
  rw [Matrix.mul_diagonal, ← hL.apply i j, Complex.star_def,
    mul_comm (conj (L j i)), mul_assoc, mul_comm (conj (L j i)), Complex.mul_conj,
    ← ofReal_mul, ofReal_re]

/- The two Hermitian tests R and J come from the same weighted matrix. -/
def witness (d : n → ℝ) (e : ℝ) (G : Matrix n n ℂ) : Matrix n n ℂ :=
  fun i j => M d e G i j / ((wt (d i) e + wt (d j) e : ℝ) : ℂ)

theorem wt_pos (d : ℝ) {e : ℝ} (he : 0 < e) : 0 < wt d e :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos he _)

theorem coeff {G : Matrix n n ℂ} (hG : G.IsHermitian) (d : n → ℝ) (e : ℝ)
    (he : 0 < e) (i j : n) :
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
  exact gain _ _ _ _ _ (add_pos (wt_pos _ he) (wt_pos _ he)) hx hy

omit [DecidableEq n] in
theorem balance {G : Matrix n n ℂ} (hG : G.IsHermitian) (d : n → ℝ)
    (e : ℝ) (he : 0 < e) :
    ∑ i, ∑ j, 2*normSq (G i j)*wt (d j) e/(wt (d i) e+wt (d j) e) = energy G := by
  let f := fun i j => 2*normSq (G i j)*wt (d j) e/(wt (d i) e+wt (d j) e)
  have h (i j : n) : f i j + f j i = 2*normSq (G i j) := by
    dsimp only [f]
    rw [← hG.apply j i, Complex.star_def, normSq_conj, add_comm (wt (d j) e)]
    have hpos := add_pos (wt_pos (d i) he) (wt_pos (d j) he)
    rw [← add_div, div_eq_iff hpos.ne']
    ring
  have ht : ∑ i, ∑ j, (f i j + f j i) = 2 * energy G := by
    simp only [h, energy, mul_sum]
  simp only [sum_add_distrib] at ht
  rw [sum_comm (f := fun i j => f j i)] at ht
  change ∑ i, ∑ j, f i j = energy G
  linarith

theorem diagonal_bound_eps {d : n → ℝ} {G : Matrix n n ℂ} {p : ℝ}
    (hG : G.IsHermitian) (h : Test (diagonal (fun i => (d i : ℂ))) G p)
    (e : ℝ) (he : 0 < e) :
    energy G ≤ 2*((Fintype.card n : ℝ)*(p+2*e^2)-(trace (A d e)).re) := by
  let C := witness d e G
  have hh := add_le_add (variational h e he (R C) (hR C)).1
    (variational h e he (J C) (hJ C)).2
  rw [two_mul, ← balance hG d e he]
  refine le_trans (le_of_eq ?_) hh
  rw [cost d e (hR C), cost d e (hJ C)]
  simp only [trace, diag_apply, Matrix.mul_apply, re_sum, im_sum, mul_sum,
    ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  exact (coeff hG d e he i j).symm


/- A positive gap would be contradicted by a sufficiently small explicit shift. -/
theorem diagonal_bound {d : n → ℝ} {G : Matrix n n ℂ} {p : ℝ}
    (hG : G.IsHermitian) (h : Test (diagonal (fun i => (d i : ℂ))) G p) :
    energy G ≤ 2*((Fintype.card n : ℝ)*p-energy (diagonal (fun i => (d i : ℂ)))) := by
  let N := (Fintype.card n : ℝ)
  let S := ∑ i, d i^2
  have hx : energy (diagonal (fun i => (d i : ℂ))) = S := by
    simp [energy, diagonal_apply, S, pow_two, apply_ite]
  rw [hx]
  by_contra! hbad
  let g := energy G - 2*(N*p-S)
  have hg : 0 < g := sub_pos.mpr hbad
  have ht : 0 < 2*N+1 := by linarith
  let e := Real.sqrt (g/(2*N+1))
  have he : 0 < e := Real.sqrt_pos.2 (div_pos hg ht)
  have heq : e^2 * (2*N+1) = g := by
    rw [show e^2 = g/(2*N+1) from Real.sq_sqrt (div_pos hg ht).le, div_mul_cancel₀ _ ht.ne']
  have htrace : (trace (A d e)).re = S+N*e^2 := by
    simp only [A, trace_diagonal, re_sum, ofReal_re, wt, sum_add_distrib, sum_const,
      card_univ, nsmul_eq_mul, S, N]
  have hb := diagonal_bound_eps hG h e he
  rw [htrace] at hb
  change energy G ≤ 2*(N*(p+2*e^2)-(S+N*e^2)) at hb
  change e^2 * (2*N+1) = energy G - 2*(N*p-S) at heq
  linarith only [hb, heq, pow_pos he 2]

theorem hermitian_bound {F G : Matrix n n ℂ} {p : ℝ} (hF : F.IsHermitian)
    (hG : G.IsHermitian) (h : Test F G p) :
    energy G ≤ 2*((Fintype.card n : ℝ)*p-energy F) := by
  obtain ⟨U,d,hu,hv,hd⟩ := spectral hF
  have hg : (Uᴴ * G * U).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul,
        conjTranspose_conjTranspose, hG.eq, Matrix.mul_assoc]
  have ht : Test (diagonal (fun i => (d i : ℂ))) (Uᴴ * G * U) p := by
    rw [← hd]
    intro u v
    rw [entry_move, entry_move, ← mass_move U hu u, ← mass_move U hu v]
    exact h _ _
  have hb := diagonal_bound hg ht
  rwa [← hd, energy_move G U hv, energy_move F U hv] at hb

omit [DecidableEq n] in
theorem test_bound {X Y : Matrix n m ℂ} {p : ℝ} (hp : 0 ≤ p) (h : Test X Y p)
    (hx : energy X = 1) (hy : energy Y = 1) :
    3 ≤ ((Fintype.card n : ℝ) + Fintype.card m)*p := by
  classical
  have hh := hermitian_bound (dil_herm X) (dil_herm Y) (test_dil h hp)
  rw [energy_dil, energy_dil, hx, hy, Fintype.card_sum, Nat.cast_add] at hh
  linarith

#print axioms Pencil.StageA.test_bound


omit [DecidableEq n] in
theorem energy_pos {X : Matrix n m ℂ} (hx : X ≠ 0) : 0 < energy X := by
  have h : ∃ i j, X i j ≠ 0 := by
    by_contra! h
    exact hx (Matrix.ext fun i j => h i j)
  obtain ⟨i,j,hij⟩ := h
  have hi : ∀ i : n, 0 ≤ ∑ j, normSq (X i j) :=
    fun i => sum_nonneg fun _ _ => normSq_nonneg _
  exact lt_of_lt_of_le ((normSq_pos.mpr hij).trans_le
    (single_le_sum (f := fun k => normSq (X i k)) (fun k _ => normSq_nonneg _) (mem_univ j)))
    (single_le_sum (fun k _ => hi k) (mem_univ i))

/- Construct two Frobenius-orthonormal vectors in the original matrix subspace. -/
def ip (X Y : Matrix n m ℂ) : ℂ := ∑ i, ∑ j, conj (X i j) * Y i j

omit [DecidableEq n] in
theorem ip_self (X : Matrix n m ℂ) : ip X X = (energy X : ℂ) := by
  simp [ip, energy, ← Complex.mul_conj, mul_comm]

omit [DecidableEq n] in
theorem ip_smul (X Y : Matrix n m ℂ) (z : ℂ) : ip X (z • Y) = z * ip X Y := by
  simp only [ip, Matrix.smul_apply, smul_eq_mul, mul_sum, mul_left_comm]

omit [DecidableEq n] in
theorem ip_sub (X Y Z : Matrix n m ℂ) : ip X (Y-Z) = ip X Y - ip X Z := by
  simp [ip, mul_sub, sum_sub_distrib]

omit [DecidableEq n] in
theorem energy_smul (X : Matrix n m ℂ) (z : ℂ) : energy (z • X) = normSq z * energy X := by
  simp [energy, normSq_mul, mul_sum]

omit [DecidableEq n] in
theorem normalize {X : Matrix n m ℂ} (hx : X ≠ 0) :
    ∃ z : ℂ, energy (z • X) = 1 := by
  have hp := energy_pos hx
  refine ⟨(↑(Real.sqrt (energy X)) : ℂ)⁻¹, ?_⟩
  rw [energy_smul, normSq_inv, normSq_ofReal, ← pow_two, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

open FiniteDimensional

omit [DecidableEq n] in
theorem two_vectors (E : Submodule ℂ (Matrix n m ℂ)) (hdim : 2 ≤ finrank ℂ E) :
    ∃ X ∈ E, ∃ Y ∈ E, energy X = 1 ∧ energy Y = 1 ∧ ip X Y = 0 := by
  classical
  have hn : E ≠ ⊥ := by
    intro he
    have := Submodule.finrank_eq_zero.mpr he
    omega
  obtain ⟨X₀,h₀,hx₀⟩ := (Submodule.ne_bot_iff E).mp hn
  obtain ⟨z,hz⟩ := normalize hx₀
  let X := z • X₀
  have hx : X ∈ E := E.smul_mem z h₀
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
  refine ⟨X,hx,w • Z,E.smul_mem w (E.sub_mem hy (E.smul_mem _ hx)),hz,hw,?_⟩
  change energy X = 1 at hz
  rw [ip_smul, show Z = Y - ip X Y • X from rfl, ip_sub, ip_smul, ip_self, hz]
  simp

omit [DecidableEq n] in
theorem combo {X Y : Matrix n m ℂ} (hx : energy X = 1) (hy : energy Y = 1)
    (ho : ip X Y = 0) (z w : ℂ) :
    energy (z • X + w • Y) = normSq z + normSq w := by
  have e (U V : Matrix n m ℂ) :
      energy (U+V) = energy U + energy V + 2*(ip V U).re := by
    simp only [energy, Matrix.add_apply, normSq_add, sum_add_distrib, ip, re_sum, mul_sum]
    simp only [mul_comm]
  rw [add_comm, e, energy_smul, energy_smul, hx, hy, ip_smul]
  have he : ip (z • X) Y = conj z * ip X Y := by
    simp only [ip, Matrix.smul_apply, smul_eq_mul, _root_.map_mul, mul_sum, mul_assoc]
  rw [he, ho]
  simp [add_comm]


/- Name the two Mathlib norm instances separately to prevent an implicit change of norm. -/
section Frobenius
attribute [local instance] Matrix.frobeniusSeminormedAddCommGroup

def frob (X : Matrix n m ℂ) : ℝ := ‖X‖

omit [DecidableEq n] in
theorem frob_sq (X : Matrix n m ℂ) : frob X ^ 2 = energy X := by
  have hn : 0 ≤ energy X := sum_nonneg fun _ _ => sum_nonneg fun _ _ => normSq_nonneg _
  have he : frob X = Real.sqrt (energy X) := by
    rw [frob, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
    simp only [energy, Complex.normSq_eq_norm_sq, Real.rpow_two]
  rw [he, Real.sq_sqrt hn]
end Frobenius

variable [DecidableEq m]
open scoped Matrix.L2OpNorm

def spectralNorm (X : Matrix n m ℂ) : ℝ := ‖X‖

omit [DecidableEq n] in
theorem entry_bound (X : Matrix n m ℂ) (u : n → ℂ) (v : m → ℂ) :
    normSq (entry X u v) ≤ (spectralNorm X)^2 * mass u * mass v := by
  let a : EuclideanSpace ℂ n := (WithLp.equiv 2 (n → ℂ)).symm u
  let b : EuclideanSpace ℂ m := (WithLp.equiv 2 (m → ℂ)).symm v
  let L : EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ n :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin X)
  have he : entry X u v = inner a (L b) := by
    change entry X u v = inner a (Matrix.toEuclideanLin X b)
    rw [entry_mat, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin_apply]
    rfl
  have ha : ‖a‖^2 = mass u := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [mass, Complex.normSq_eq_norm_sq]
    rfl
  have hb : ‖b‖^2 = mass v := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [mass, Complex.normSq_eq_norm_sq]
    rfl
  have hL : spectralNorm X = ‖L‖ := Matrix.l2_opNorm_def X
  have h := (norm_inner_le_norm (𝕜 := ℂ) a (L b)).trans
    (mul_le_mul_of_nonneg_left (L.le_opNorm b) (norm_nonneg _))
  rw [he, Complex.normSq_eq_norm_sq, ← ha, ← hb, hL]
  apply le_trans (pow_le_pow_left (norm_nonneg _) h 2)
  exact le_of_eq (by ring)

omit [DecidableEq n] [DecidableEq m] in
theorem entry_combo (X Y : Matrix n m ℂ) (z w : ℂ) (u : n → ℂ) (v : m → ℂ) :
    entry (z • X + w • Y) u v = z * entry X u v + w * entry Y u v := by
  simp only [entry, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add, add_mul,
    sum_add_distrib, mul_sum, mul_assoc, mul_left_comm]

omit [DecidableEq n] in
theorem from_norms (E : Submodule ℂ (Matrix n m ℂ)) {p : ℝ}
    (cap : ∀ Z ∈ E, spectralNorm Z ^ 2 ≤ p * frob Z ^ 2)
    {X Y : Matrix n m ℂ} (ex : X ∈ E) (ey : Y ∈ E)
    (hx : energy X = 1) (hy : energy Y = 1) (ho : ip X Y = 0) : Test X Y p := by
  intro u v
  let z := entry X u v
  let w := entry Y u v
  let Z := conj z • X + conj w • Y
  have ez : Z ∈ E := E.add_mem (E.smul_mem _ ex) (E.smul_mem _ ey)
  have h₁ := cap Z ez
  rw [frob_sq, combo hx hy ho, normSq_conj, normSq_conj] at h₁
  have h := (entry_bound Z u v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₁ (mass_pos u)) (mass_pos v))
  have h₂ : entry Z u v = ((normSq z + normSq w : ℝ) : ℂ) := by
    rw [ofReal_add, ← Complex.mul_conj, ← Complex.mul_conj]
    dsimp only [Z]
    rw [entry_combo, mul_comm (conj z), mul_comm (conj w)]
  rw [h₂, normSq_ofReal] at h
  change normSq z + normSq w ≤ _
  rcases (add_nonneg (normSq_nonneg z) (normSq_nonneg w)).eq_or_lt with hz | hz
  · rw [← hz]
    have hp : 0 ≤ p := by
      have hh := cap X ex
      rw [frob_sq, hx, mul_one] at hh
      exact (sq_nonneg _).trans hh
    exact mul_nonneg (mul_nonneg hp (mass_pos _)) (mass_pos _)
  · apply le_of_mul_le_mul_left _ hz
    linarith only [h]

/- Every complex matrix subspace of dimension at least two obeys the sharp bound.
    Both norms use the corresponding Mathlib instances. -/
omit [DecidableEq n] in
theorem stageA (E : Submodule ℂ (Matrix n m ℂ)) (hdim : 2 ≤ finrank ℂ E) (p : ℝ)
    (cap : ∀ Z ∈ E, spectralNorm Z ^ 2 ≤ p * frob Z ^ 2) :
    3 ≤ ((Fintype.card n : ℝ) + Fintype.card m)*p := by
  obtain ⟨X,ex,Y,ey,hx,hy,ho⟩ := two_vectors E hdim
  have hp := cap X ex
  rw [frob_sq, hx, mul_one] at hp
  exact test_bound ((sq_nonneg _).trans hp) (from_norms E cap ex ey hx hy ho) hx hy

#print axioms Pencil.StageA.stageA

omit [DecidableEq n] in
theorem op_smul (z : ℂ) (X : Matrix n m ℂ) :
    spectralNorm (z • X) = ‖z‖ * spectralNorm X := norm_smul _ _

omit [DecidableEq n] in
theorem op_pos (Z : Matrix n m ℂ) : 0 ≤ spectralNorm Z := norm_nonneg _

omit [DecidableEq n] in
theorem op_zero : spectralNorm (0 : Matrix n m ℂ) = 0 := norm_zero

/- Compactness gives an actual maximizer on the Frobenius unit sphere. -/
section Maximum
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

omit [DecidableEq n] in
theorem attained (E : Submodule ℂ (Matrix n m ℂ)) (hdim : 2 ≤ finrank ℂ E) :
    ∃ X ∈ E, frob X = 1 ∧
      (∀ Z ∈ E, spectralNorm Z ^ 2 ≤ spectralNorm X ^ 2 * frob Z ^ 2) ∧
      3 ≤ ((Fintype.card n : ℝ) + Fintype.card m)*spectralNorm X ^ 2 := by
  let L : Matrix n m ℂ →ₗ[ℂ] EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ n :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  have hc : Continuous (spectralNorm (n := n) (m := m)) :=
    L.continuous_of_finiteDimensional.norm
  letI : ProperSpace (Matrix n m ℂ) := FiniteDimensional.proper ℂ _
  have compact := (isCompact_sphere (0 : Matrix n m ℂ) 1).inter_right
    E.closed_of_finiteDimensional
  have unit (Z : Matrix n m ℂ) (h : energy Z = 1) : Z ∈ Metric.sphere (0 : Matrix n m ℂ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    rw [← frob_sq] at h
    change ‖Z‖ ^ 2 = 1 at h
    nlinarith [norm_nonneg Z]
  obtain ⟨V,hV,_,_,hv,_⟩ := two_vectors E hdim
  obtain ⟨X,⟨hX,hex⟩,hmax⟩ := compact.exists_isMaxOn ⟨V,unit V hv,hV⟩ hc.continuousOn
  have hcap : ∀ Z ∈ E, spectralNorm Z ^ 2 ≤ spectralNorm X ^ 2 * frob Z ^ 2 := by
    intro Z hZ
    rw [frob_sq]
    by_cases hz : Z = 0
    · simp [hz, op_zero, energy]
    obtain ⟨z,hu⟩ := normalize hz
    have hm : spectralNorm (z • Z) ≤ spectralNorm X :=
      hmax (show z • Z ∈ Metric.sphere (0 : Matrix n m ℂ) 1 ∩ (E : Set (Matrix n m ℂ))
        from ⟨unit _ hu, E.smul_mem z hZ⟩)
    have hpos : 0 ≤ spectralNorm (z • Z) := op_pos _
    have ht := mul_le_mul_of_nonneg_right (pow_le_pow_left hpos hm 2) (energy_pos hz).le
    rw [op_smul, mul_pow, ← normSq_eq_norm_sq, mul_right_comm, ← energy_smul, hu, one_mul] at ht
    exact ht
  rw [Metric.mem_sphere, dist_zero_right] at hX
  exact ⟨X,hex,hX,hcap,stageA E hdim _ hcap⟩

end Maximum
#print axioms Pencil.StageA.attained
end Pencil.StageA

