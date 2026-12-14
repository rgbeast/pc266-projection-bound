import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- Finite-dimensional scalar core. The eigenbasis data are hypotheses.
   See README.md for their exact meaning and the limits of this check. -/
noncomputable section
namespace Pencil
open Finset
variable {ι : Type} [Fintype ι]

-- u*Au = a, the selected component of u*Mu is t*a and the other is b.
theorem line {a b t p : ℝ} (ha : 0 < a)
    (h : a^2 + (t*a)^2 + b^2 ≤ p*a) :
    a*t^2 ≤ p-a := by
  apply le_of_mul_le_mul_right _ ha
  nlinarith [sq_nonneg b]

theorem line_eq {a b t p : ℝ}
    (h : a^2 + (t*a)^2 + b^2 ≤ p*a) (hs : a*t^2 = p-a) : b = 0 := by
  nlinarith [congrArg (fun x : ℝ => x*a) hs, sq_nonneg b]

-- A certificate for one Hermitian part, in its orthonormal eigenbasis.
structure Lines (ι : Type) [Fintype ι] (p cost : ℝ) where
  a : ι → ℝ
  b : ι → ℝ
  t : ι → ℝ
  pos : ∀ i, 0 < a i
  test : ∀ i, (a i)^2 + (t i*a i)^2 + (b i)^2 ≤ p*a i
  traceA : ∑ i, a i = 1
  traceHL : ∑ i, a i * (t i)^2 = cost

theorem Lines.bound {p cost : ℝ} (h : Lines ι p cost) :
    cost ≤ (Fintype.card ι : ℝ)*p - 1 := by
  rw [← h.traceHL]
  calc
    _ ≤ ∑ i, (p - h.a i) := sum_le_sum fun i _ => line (h.pos i) (h.test i)
    _ = _ := by rw [sum_sub_distrib, h.traceA, sum_const, card_univ, nsmul_eq_mul]

-- The two summands in the original diagonal basis.
def partR (d : ι → ℝ) (B : ι → ι → ℂ) (i j : ι) : ℝ :=
  2 * (((B i j).re*d j + (B j i).re*d i)^2 +
       ((B i j).im*d j - (B j i).im*d i)^2) / 4 / (d i^2+d j^2)

def partI (d : ι → ℝ) (B : ι → ι → ℂ) (i j : ι) : ℝ :=
  2 * (((B i j).im*d j + (B j i).im*d i)^2 +
       ((B i j).re*d j - (B j i).re*d i)^2) / 4 / (d i^2+d j^2)

def adj (B : ι → ι → ℂ) (i j : ι) : ℂ := star (B j i)
def weight (B : ι → ι → ℂ) (i j : ι) := (B i j).re^2 + (B i j).im^2

omit [Fintype ι] in
theorem pair (d : ι → ℝ) (hd : ∀ i, 0 < d i) (B : ι → ι → ℂ) (i j : ι) :
    partR d B i j + partI d B i j + partR d (adj B) i j + partI d (adj B) i j =
      weight B i j + weight B j i := by
  have hp : 0 < d i^2 + d j^2 := add_pos (pow_pos (hd i) _) (pow_pos (hd j) _)
  simp [partR, partI, weight, adj, Complex.star_def]
  field_simp [ne_of_gt hp]
  ring

def total (f : ι → ι → ℝ) : ℝ := ∑ i, ∑ j, f i j

theorem block_bound {d : ι → ℝ} (hd : ∀ i, 0 < d i) {B : ι → ι → ℂ} {p : ℝ}
    (r : Lines ι p (total (partR d B))) (q : Lines ι p (total (partI d B)))
    (s : Lines ι p (total (partR d (adj B)))) (t : Lines ι p (total (partI d (adj B)))) :
    total (weight B) ≤ 2*((Fintype.card ι : ℝ)*p-1) := by
  have h := congrArg (total (ι := ι)) (funext fun i => funext fun j => pair d hd B i j)
  simp only [total, sum_add_distrib] at h
  rw [sum_comm (f := fun i j => weight B j i)] at h
  unfold total at *
  linarith [r.bound, q.bound, s.bound, t.bound]

theorem pencil_bound {d : ι → ℝ} (hd : ∀ i, 0 < d i) {B : ι → ι → ℂ} {p : ℝ}
    (r : Lines ι p (total (partR d B))) (q : Lines ι p (total (partI d B)))
    (s : Lines ι p (total (partR d (adj B)))) (t : Lines ι p (total (partI d (adj B))))
    (a b : ℕ)
    (tail : 1 ≤ total (weight B) + ((a:ℝ)+b-2*(Fintype.card ι : ℝ))*p) :
    3 ≤ ((a:ℝ)+b)*p := by
  linarith [block_bound hd r q s t]

-- Equality algebra. The first two inputs are MT = 0 and TM* = 2G.
-- The last one is the diagonal of the adjoint pair's M' T'* = 2G.
theorem rigid [DecidableEq ι] {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (B T : ι → ι → ℂ) (p : ℝ)
    (hzero : ∀ i k, ∑ j, (B i j * (d j : ℂ)) * T j k = 0)
    (hdiag : ∀ j l, ∑ k, T j k * star (B l k * (d k : ℂ)) =
        if j = l then ((2*(p-d l^2) : ℝ) : ℂ) else 0)
    (hadj : ∀ j, ∑ i, 2 * d i^2 * weight B i j / (d i^2+d j^2) =
        2*(p-d j^2)) : ∀ j, d j^2 = p := by
  intro l
  by_contra hn
  have hn' : 2*(p-d l^2) ≠ 0 := by intro h; apply hn; linarith
  have col : ∀ i, B i l = 0 := by
    intro i
    have e : (B i l * (d l : ℂ)) * ((2*(p-d l^2) : ℝ) : ℂ) = 0 := by
      calc
        _ = ∑ j, (B i j * (d j : ℂ)) * (∑ k, T j k * star (B l k * (d k : ℂ))) := by
          simp only [hdiag, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
        _ = ∑ k, (∑ j, (B i j * (d j : ℂ)) * T j k) * star (B l k * (d k : ℂ)) := by
          simp only [mul_sum, sum_mul, mul_assoc]
          rw [sum_comm]
        _ = 0 := by simp [hzero]
    exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right
      (Complex.ofReal_ne_zero.mpr hn'))).resolve_right
      (Complex.ofReal_ne_zero.mpr (ne_of_gt (hd l)))
  have he := hadj l
  simp [weight, col] at he
  apply hn'
  linarith

#print axioms Pencil.line_eq
theorem Lines.saturated {p cost : ℝ} (h : Lines ι p cost)
    (ht : cost = (Fintype.card ι : ℝ)*p - 1) (j : ι) :
    h.a j * (h.t j)^2 = p-h.a j ∧ h.b j = 0 := by
  have he : h.a j * (h.t j)^2 = p-h.a j := by
    by_contra hn
    have hlt : ∑ i, h.a i*(h.t i)^2 < ∑ i, (p-h.a i) :=
      sum_lt_sum (fun i _ => line (h.pos i) (h.test i))
        ⟨j, mem_univ j, lt_of_le_of_ne (line (h.pos j) (h.test j)) hn⟩
    rw [h.traceHL, sum_sub_distrib, h.traceA, sum_const, card_univ, nsmul_eq_mul] at hlt
    exact (ne_of_lt hlt) ht
  exact ⟨he, line_eq (h.test j) he⟩

-- Cover the omitted part by a list of squared row and column norms.
theorem from_cover {d : ι → ℝ} (hd : ∀ i, 0 < d i) {B : ι → ι → ℂ} {p : ℝ}
    (r : Lines ι p (total (partR d B))) (q : Lines ι p (total (partI d B)))
    (s : Lines ι p (total (partR d (adj B)))) (t : Lines ι p (total (partI d (adj B))))
    (a b : ℕ) {κ : Type} [Fintype κ] (c : κ → ℝ)
    (hc : ∀ i, c i ≤ p)
    (count : Fintype.card κ + 2 * Fintype.card ι = a+b)
    (cover : 1 ≤ total (weight B) + ∑ i, c i) :
    3 ≤ ((a:ℝ)+b)*p := by
  have h : ∑ i, c i ≤ ∑ _i : κ, p := sum_le_sum fun i _ => hc i
  rw [sum_const, card_univ, nsmul_eq_mul] at h
  have e : (Fintype.card κ : ℝ) + 2 * Fintype.card ι = (a:ℝ)+b := by
    exact_mod_cast count
  apply pencil_bound hd r q s t
  rw [← e, add_sub_cancel_right]
  exact cover.trans (add_le_add_left h _)

#print axioms Pencil.Lines.saturated
#print axioms Pencil.from_cover
#print axioms Pencil.pencil_bound
#print axioms Pencil.rigid
end Pencil
