import Physical
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace Pencil.Bridges
open Finset Pencil.Physical Pencil.StageD
open scoped ComplexConjugate Matrix InnerProductSpace Topology ComplexOrder
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {a b k i j : Type} [Fintype a] [Fintype b] [Fintype k] [Fintype i] [Fintype j]

/- E. Finite amplitudes and the two partial traces of a pure state. -/
def pure (ψ : i → ℂ) : Matrix i i ℂ := fun z w => ψ z * conj (ψ w)
def left (ρ : Matrix (i × j) (i × j) ℂ) : Matrix i i ℂ :=
  fun z w => ∑ l, ρ (z,l) (w,l)
def right (ρ : Matrix (i × j) (i × j) ℂ) : Matrix j j ℂ :=
  fun z w => ∑ l, ρ (l,z) (l,w)
def amp (x : i → AB a b) (z : i × (a × b)) := x z.1 z.2
def gram (x : i → AB a b) : Matrix i i ℂ := left (pure (amp x))
def residual (x : i → AB a b) := right (pure (amp x))

theorem gram_entry (x : i → AB a b) (z w : i) :
    gram x z w = (inner (x w) (x z) : ℂ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [gram,left,pure,amp,Matrix.dotProduct,mul_comm]

theorem residual_psd (x : i → AB a b) : (residual x).PosSemidef := by
  let M : Matrix (a × b) i ℂ := fun z l => x l z
  have he : residual x = M * Mᴴ := by
    ext z w
    simp [residual,right,pure,amp,M,Matrix.mul_apply,Complex.star_def]
  rw [he]
  exact Matrix.posSemidef_self_mul_conjTranspose M

theorem residual_trace (x : i → AB a b) :
    (residual x).trace = ((∑ z, ‖x z‖^2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply,residual,right,pure,amp]
  rw [sum_comm,Complex.ofReal_sum]
  apply sum_congr rfl
  intro l _
  rw [PiLp.norm_sq_eq_of_L2,Complex.ofReal_sum]
  simp [Complex.mul_conj,Complex.normSq_eq_norm_sq]

def quadratic (ρ : Matrix (a × b) (a × b) ℂ) (v : AB a b) :=
  ∑ z, ∑ w, conj (v z) * ρ z w * v w

theorem quadratic_eq (x : i → AB a b) (v : AB a b) :
    quadratic (residual x) v = (density x v : ℂ) := by
  simp only [quadratic,residual,right,pure,amp,mul_sum,sum_mul,density,Complex.ofReal_sum]
  simp_rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,
    EuclideanSpace.inner_eq_star_dotProduct,Matrix.dotProduct,map_sum]
  conv_lhs =>
    arg 2; ext z; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_comm,sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  simp [Complex.star_def]
  ring

theorem sep_form (x : i → AB a b) (y : j → AB a b)
    (h : residual x = residual y) : ∀ v, density x v = density y v := by
  intro v
  apply Complex.ofReal_injective
  rw [← quadratic_eq,← quadratic_eq,h]

theorem successive_trace (x : Bool × k → AB a b) :
    right (right (pure (fun z : k × Bool × (a × b) => x (z.2.1,z.1) z.2.2))) =
    residual x := by
  ext z w
  simp [residual,right,pure,amp,Fintype.sum_prod_type]

/- F. Spectral entropy in nats. The columns U are the eigenvectors of QC. -/
def entropy (d : i → ℝ) := -∑ l, d l * Real.log (d l)

structure Spectrum [DecidableEq i] (M : Matrix i i ℂ) (d : j → ℝ) (U : i → j → ℂ) : Prop where
  pos : ∀ l, 0 ≤ d l
  res : ∀ z w, ∑ l, U z l * conj (U w l) = if z = w then 1 else 0
  col : ∀ l, ∑ z, ‖U z l‖^2 = 1
  decomp : ∀ z w, M z w = ∑ l, (d l : ℂ) * (U z l * conj (U w l))

def klein (x y : ℝ) := x * Real.log x - x * Real.log y + y - x

theorem klein_strict {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hne : x ≠ y) :
    0 < klein x y := by
  rcases hx.eq_or_lt with h | h
  · simp [← h,klein,hy]
  have ne : y/x ≠ 1 := fun e => hne ((div_eq_one_iff_eq h.ne').mp e).symm
  have t := Real.log_lt_sub_one_of_pos (div_pos hy h) ne
  rw [Real.log_div hy.ne' h.ne'] at t
  have g := mul_lt_mul_of_pos_right t h
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ h.ne'] at g
  unfold klein
  linarith

theorem klein_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ klein x y := by
  by_cases e : x = y
  · simp [klein,e]
  exact (klein_strict hx hy e).le

variable [DecidableEq i]
theorem Spectrum.row {M : Matrix i i ℂ} {d : j → ℝ} {U : i → j → ℂ}
    (h : Spectrum M d U) (z : i) : ∑ l, ‖U z l‖^2 = 1 := by
  apply Complex.ofReal_injective
  simpa [Complex.ofReal_sum,Complex.mul_conj,Complex.normSq_eq_norm_sq] using
    h.res z z

theorem Spectrum.diag {M : Matrix i i ℂ} {d : j → ℝ} {U : i → j → ℂ}
    (h : Spectrum M d U) (z : i) :
    (M z z).re = ∑ l, ‖U z l‖^2 * d l := by
  rw [h.decomp]
  simp [← Complex.ofReal_pow,Complex.re_sum,Complex.mul_conj,Complex.normSq_eq_norm_sq,mul_comm]

def gap (d : j → ℝ) (U : i → j → ℂ) (w : i → ℝ) :=
  ∑ z, ∑ l, ‖U z l‖^2 * klein (d l) (w z)

theorem gap_identity {M : Matrix i i ℂ} {d : j → ℝ} {U : i → j → ℂ}
    (h : Spectrum M d U) (w : i → ℝ) (hw : ∑ z, w z = 1) (hd : ∑ l, d l = 1) :
    gap d U w = -entropy d - ∑ z, (M z z).re * Real.log (w z) := by
  have col (f : j → ℝ) :
      ∑ z, ∑ l, ‖U z l‖^2 * f l = ∑ l, f l := by
    rw [sum_comm]
    simp_rw [← sum_mul,h.col,one_mul]
  have row : ∑ z, ∑ l, ‖U z l‖^2 * w z = 1 := by
    simp_rw [← sum_mul,h.row,one_mul,hw]
  unfold gap klein entropy
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,neg_neg]
  rw [col (fun l => d l * Real.log (d l)),row,col d,hd,add_sub_cancel_right]
  congr 1
  simp_rw [h.diag,sum_mul,mul_assoc]

theorem gap_zero {M : Matrix i i ℂ} {d : j → ℝ} {U : i → j → ℂ}
    (h : Spectrum M d U) {w : i → ℝ} (hw : ∀ z, 0 < w z)
    (hz : gap d U w = 0) (z y : i) :
    M z y = if z = y then (w z : ℂ) else 0 := by
  have nn (a : i) (l : j) : 0 ≤ ‖U a l‖^2 * klein (d l) (w a) :=
    mul_nonneg (sq_nonneg _) (klein_nonneg (h.pos l) (hw a))
  have hz' := (sum_eq_zero_iff_of_nonneg
    (fun a _ => sum_nonneg fun l _ => nn a l)).mp hz z (mem_univ _)
  have he := (sum_eq_zero_iff_of_nonneg (fun l _ => nn z l)).mp hz'
  rw [h.decomp]
  calc
    _ = (w z : ℂ) * ∑ l, U z l * conj (U y l) := by
      rw [mul_sum]
      refine sum_congr rfl fun l _ => ?_
      by_cases hu : U z l = 0
      · simp [hu]
      have hd : d l = w z := by
        by_contra hn
        exact (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hu))
          (klein_strict (h.pos l) (hw z) hn)).ne' (he l (mem_univ _))
      rw [hd]
    _ = _ := by rw [h.res]; split <;> simp

def prob (p : ℝ) (q : Bool) := if q then p else 1-p

theorem info_identity [DecidableEq k] (x : Bool × k → AB a b)
    {d : j → ℝ} {U : Bool × k → j → ℂ}
    (h : Spectrum (gram x) d U) {p : ℝ} {t : k → ℝ}
    (hp : 0 < p) (half : p < 1/2) (ht : ∀ l, 0 < t l)
    (ht1 : ∑ l, t l = 1) (hd : ∑ l, d l = 1)
    (qdiag : ∀ q, (left (gram x) q q).re = prob p q)
    (cdiag : ∀ l, (right (gram x) l l).re = t l) :
    gap d U (weight p t) = entropy (prob p) + entropy t - entropy d := by
  have hw : ∑ z, weight p t z = 1 := by
    rw [Fintype.sum_prod_type]
    simp [weight,← mul_sum,ht1,Fintype.sum_bool]
  have hq (q) : 0 < prob p q := by unfold prob; split <;> linarith
  rw [gap_identity h _ hw hd,Fintype.sum_prod_type]
  have he (q l) : Real.log (weight p t (q,l)) =
      Real.log (prob p q) + Real.log (t l) :=
    Real.log_mul (hq q).ne' (ht l).ne'
  simp_rw [he,mul_add,sum_add_distrib]
  have fq (q) : ∑ l, (gram x (q,l) (q,l)).re = prob p q := by
    simpa [left,Complex.re_sum] using qdiag q
  have fc (l) : ∑ q, (gram x (q,l) (q,l)).re = t l := by
    simpa [right,Complex.re_sum] using cdiag l
  rw [sum_comm (f := fun q l => (gram x (q,l) (q,l)).re * Real.log (t l))]
  simp_rw [← sum_mul,fq,fc]
  unfold entropy
  ring

theorem information [DecidableEq k] (x : Bool × k → AB a b)
    {d : j → ℝ} {U : Bool × k → j → ℂ}
    (h : Spectrum (gram x) d U) {p : ℝ} {t : k → ℝ}
    (hp : 0 < p) (half : p < 1/2) (ht : ∀ l, 0 < t l)
    (ht1 : ∑ l, t l = 1) (hd : ∑ l, d l = 1)
    (qdiag : ∀ q, (left (gram x) q q).re = prob p q)
    (cdiag : ∀ l, (right (gram x) l l).re = t l) :
    let I := entropy (prob p) + entropy t - entropy d
    0 ≤ I ∧ (I = 0 → Independent x p t) := by
  dsimp only
  rw [← info_identity x h hp half ht ht1 hd qdiag cdiag]
  have hw (z : Bool × k) : 0 < weight p t z := by
    unfold weight
    exact mul_pos (by split <;> linarith) (ht _)
  constructor
  · exact sum_nonneg fun z _ => sum_nonneg fun l _ =>
      mul_nonneg (sq_nonneg _) (klein_nonneg (h.pos l) (hw z))
  intro e z w
  rw [← gram_entry,gap_zero h hw e]
  by_cases eq : z = w
  · simp [eq]
  · simp [eq,Ne.symm eq]

/- G. Scalar spectral estimate, valid on the positive support. -/
theorem log_minorant {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    (b-a) - (b-a)^2/(b+r) + r * (1-a/b) ≤
      (a+r)*(Real.log b-Real.log a) := by
  have t := Real.log_le_sub_one_of_pos (show 0 < (a+r)/(b+r) by positivity)
  have s := Real.log_le_sub_one_of_pos (show 0 < (a*(b+r))/(b*(a+r)) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at t
  rw [Real.log_div (by positivity) (by positivity)] at s
  rw [Real.log_mul ha.ne' (by positivity),Real.log_mul hb.ne' (by positivity)] at s
  have e : (b-a) - (b-a)^2/(b+r) + r*(1-a/b) =
      (a+r)*(2 - (a+r)/(b+r) - (a*(b+r))/(b*(a+r))) := by
    field_simp
    ring
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

theorem inv_tangent {b r t : ℝ} (hb : 0 < b) (hr : 0 < r) (ht : 0 ≤ t) :
    1/(b+r) ≤ (t^2 * (1/b) + 1/r)/(1+t)^2 := by
  field_simp
  apply (div_le_div_iff (by positivity) (by positivity)).mpr
  nlinarith [sq_nonneg (b-r*t)]

structure Moments (b w : j → ℝ) (a δ r N : ℝ) : Prop where
  pos : ∀ l, 0 < b l
  nonneg : ∀ l, 0 ≤ w l
  mean : ∑ l, w l * (b l-a) = δ
  second : ∑ l, w l * (b l-a)^2 = δ * r^2 * N
  inverse : ∑ l, w l * ((b l-a)^2 / b l) ≤ δ

theorem spectral_gain {b w : j → ℝ} {a δ r N : ℝ}
    (h : Moments b w a δ r N) (ha : 0 < a) (hr : 0 < r) (hn : 0 ≤ N) :
    δ / (a+r) / (1+r*N) ≤ ∑ l, w l * (Real.log (b l) - Real.log a) := by
  let t := r*N
  have ht : 0 ≤ t := mul_nonneg hr.le hn
  let T := ∑ l, w l * ((b l-a)^2 / b l)
  have cut : ∑ l, w l * ((b l-a)^2 / (b l+r)) ≤ δ*t/(1+t) := by
    calc
      _ ≤ ∑ l, (t^2 * (w l * ((b l-a)^2 / b l)) + w l * (b l-a)^2 / r)/(1+t)^2 := by
        apply sum_le_sum
        intro l _
        have hh := mul_le_mul_of_nonneg_left (inv_tangent (h.pos l) hr ht)
          (mul_nonneg (h.nonneg l) (sq_nonneg (b l-a)))
        convert hh using 1 <;> ring
      _ = (t^2 * T + δ*r^2*N/r)/(1+t)^2 := by
        rw [← sum_div,sum_add_distrib,← mul_sum,← sum_div,h.second]
      _ ≤ (t^2 * δ + δ*r^2*N/r)/(1+t)^2 := by
        gcongr
        exact h.inverse
      _ = _ := by
        dsimp [t]
        field_simp
        ring
  have harm : 0 ≤ ∑ l, w l * (1-a/b l) := by
    have e : a * (∑ l, w l * (1-a/b l)) = δ - T := by
      dsimp only [T]
      rw [← h.mean,← sum_sub_distrib,mul_sum]
      refine sum_congr rfl fun l _ => ?_
      have hl := h.pos l
      field_simp
      ring
    exact nonneg_of_mul_nonneg_right (e.symm ▸ sub_nonneg.mpr h.inverse : 0 ≤ a * _) ha
  have e : δ / (a+r) / (1+r*N) = (δ - δ*t/(1+t))/(a+r) := by
    dsimp [t]
    field_simp
    ring
  rw [e]
  apply (div_le_iff₀ (by positivity : 0 < a+r)).mpr
  calc
    _ ≤ ∑ l, w l * ((b l-a)-(b l-a)^2/(b l+r) + r*(1-a/b l)) := by
      have aux (l : j) :
          w l * ((b l-a)-(b l-a)^2/(b l+r) + r*(1-a/b l)) =
          w l * (b l-a) - w l * ((b l-a)^2/(b l+r)) + r*(w l*(1-a/b l)) := by ring
      simp_rw [aux,sum_add_distrib,sum_sub_distrib,h.mean,← mul_sum]
      exact (sub_le_sub_left cut δ).trans (le_add_of_nonneg_right (mul_nonneg hr.le harm))
    _ ≤ _ := by
      rw [sum_mul]
      refine sum_le_sum fun l _ => ?_
      rw [mul_assoc, mul_comm _ (a+r)]
      exact mul_le_mul_of_nonneg_left (log_minorant ha (h.pos l) hr) (h.nonneg l)

/-- Rank-one perturbation in the positive eigenbasis of the updated block.
z includes the factor r. The last inequality says diag(b) ≥ z z*. -/
structure Update (b : j → ℝ) (u z : j → ℂ) (a r N : ℝ) : Prop where
  pos : ∀ l, 0 < b l
  size : ∑ l, ‖z l‖^2 = r^2*N
  eigen : ∀ l, ((b l-a : ℝ) : ℂ)*u l = z l * ∑ m, conj (z m) * u m
  order : ∀ f : j → ℂ, ‖∑ l, conj (z l)*f l‖^2 ≤ ∑ l, b l * ‖f l‖^2

theorem update_moments {b : j → ℝ} {u z : j → ℂ} {a r N : ℝ}
    (h : Update b u z a r N) :
    Moments b (fun l => ‖u l‖^2) a (‖∑ l, conj (z l)*u l‖^2) r N := by
  let c := ∑ l, conj (z l)*u l
  have sq (l) : ‖u l‖^2 * (b l-a)^2 = ‖c‖^2 * ‖z l‖^2 := by
    have e := congrArg (fun x : ℂ => ‖x‖^2) (h.eigen l)
    dsimp only at e
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,norm_mul,mul_pow] at e
    simpa only [c,mul_comm] using e
  have inv : ∑ l, ‖z l‖^2/b l ≤ 1 := by
    let f := fun l => z l / (b l : ℂ)
    have e : ∑ l, conj (z l)*f l = ((∑ l, ‖z l‖^2/b l : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [Complex.ofReal_div,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
      dsimp [f]
      ring
    have e' (l) : b l * ‖f l‖^2 = ‖z l‖^2/b l := by
      have hb := h.pos l
      dsimp only [f]
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb]
      field_simp
      ring
    have g := h.order f
    simp_rw [e,e',Complex.norm_real,Real.norm_eq_abs,sq_abs] at g
    nlinarith
  refine ⟨h.pos,fun _ => sq_nonneg _,?_,?_,?_⟩
  · apply Complex.ofReal_injective
    change ((∑ l, ‖u l‖^2*(b l-a) : ℝ) : ℂ) = ((‖c‖^2 : ℝ) : ℂ)
    rw [Complex.ofReal_sum,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,mul_comm]
    conv_rhs => arg 2; dsimp only [c]
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [Complex.ofReal_mul,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    have he := congrArg (starRingEnd ℂ) (h.eigen l)
    change conj (_ * u l) = conj (z l * c) at he
    rw [map_mul,map_mul,Complex.conj_ofReal] at he
    linear_combination u l * he
  · simp_rw [sq,← mul_sum,h.size]
    dsimp [c]
    ring
  · simp_rw [← mul_div_assoc,sq,mul_div_assoc,← mul_sum]
    exact mul_le_of_le_one_right (sq_nonneg _) inv


def gain (y : k → AB a b) (p : ℝ) (β : j → ℝ) (u : k → j → ℂ) :=
  ∑ l, ‖y l‖^2 * ∑ m, ‖u l m‖^2 * (Real.log (β m) - Real.log (p * ‖y l‖^2))

/-- Spectral data of a trial comparator, using the positive support only.
The old eigenvectors have coordinates u, and z is r times the product. -/
def Trials (j : Type) [Fintype j] (y : k → AB a b) (p base er : ℝ) :=
  ∀ (f : H a) (g : H b) (r : ℝ), 0 < r →
    let v := pureVec f g
    ∃ (β : j → ℝ) (u : k → j → ℂ) (z : j → ℂ),
      (∀ l, Update β (u l) z (p*‖y l‖^2) r (‖v‖^2)) ∧
      (∀ l, ‖y l‖^2 * ‖∑ m, conj (z m)*u l m‖^2 =
        r^2 * ‖(inner (y l) v : ℂ)‖^2) ∧
      er ≤ base + Real.log (1+r^2*‖v‖^2) - gain y p β u

theorem trial_estimate {y : k → AB a b} {p base er : ℝ}
    (hp : 0 < p) (hy : ∀ l, y l ≠ 0) (data : Trials j y p base er) :
    Trial y p base er := by
  intro f g r hr
  let v := pureVec f g
  obtain ⟨β,u,z,h,o,e⟩ := data f g r hr
  refine ⟨_,e,sub_le_sub (add_le_add_left ?_ _) ?_⟩
  · have hl := Real.log_le_sub_one_of_pos (show 0 < 1+r^2*‖v‖^2 by positivity)
    simpa [v] using hl
  unfold tailGain gain
  rw [sum_div,mul_sum]
  apply sum_le_sum
  intro l _
  have hn := norm_pos_iff.mpr (hy l)
  have he := spectral_gain (update_moments (h l)) (by positivity) hr (sq_nonneg _)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  simp only [← mul_div_assoc]
  rw [o l]

/- H. Compactness from bounded finite witnesses and continuous equations. -/
theorem compact_locus {X Y L : Type} [NormedAddCommGroup X] [ProperSpace X]
    [TopologicalSpace Y] [T2Space Y] (F G : L → X → Y)
    (hf : ∀ l, Continuous (F l)) (hg : ∀ l, Continuous (G l)) :
    IsCompact {x : X | ‖x‖ ≤ 1 ∧ ∀ l, F l x = G l x} := by
  have hc : IsClosed {x | ∀ l, F l x = G l x} := by
    rw [Set.setOf_forall]
    exact isClosed_iInter fun l => isClosed_eq (hf l) (hg l)
  simpa [Metric.closedBall,dist_zero_right,Set.inter_def] using
    (isCompact_closedBall (0 : X) 1).inter_right hc

open Filter
def mixedCost (w d : i → ℝ) (base c r : ℝ) :=
  base - ∑ l, w l * Real.log ((1-r)*d l+r*c)

theorem white_noise (w d : i → ℝ) (base c : ℝ)
    (support : ∀ l, d l = 0 → w l = 0) :
    Tendsto (mixedCost w d base c) (𝓝[>] 0) (𝓝 (mixedCost w d base c 0)) := by
  unfold mixedCost
  refine Tendsto.const_sub _ (tendsto_finset_sum _ fun l _ => ?_)
  by_cases e : d l = 0
  · simp [support l e,tendsto_const_nhds]
  have hi : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  exact tendsto_const_nhds.mul ((((tendsto_const_nhds.sub hi).mul tendsto_const_nhds).add
    (hi.mul tendsto_const_nhds)).log (by simpa using e))

theorem approx_cost (w d : i → ℝ) (base c target : ℝ)
    (support : ∀ l, d l = 0 → w l = 0)
    (ht : mixedCost w d base c 0 < target) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ mixedCost w d base c r < target := by
  have low : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := eventually_mem_nhdsWithin
  have high : ∀ᶠ r in 𝓝[>] (0:ℝ), r < 1 :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds one_pos)
  exact (low.and (high.and ((white_noise w d base c support).eventually
    (gt_mem_nhds ht)))).exists

/-- Product comparator in marginal eigenbases. r is the joint diagonal
of the input, d is the AB spectrum shared with QC by purification. -/
theorem product_cost (q : i → ℝ) (d : j → ℝ) (r : i → j → ℝ)
    (hq : ∀ z, 0 < q z) (hd : ∀ l, 0 ≤ d l)
    (row : ∀ z, ∑ l, r z l = q z) (col : ∀ l, ∑ z, r z l = d l)
    (support : ∀ z l, d l = 0 → r z l = 0) :
    -(∑ z, ∑ l, r z l * Real.log (q z*d l)) = entropy q + entropy d := by
  have he (z l) : r z l * Real.log (q z*d l) =
      r z l * Real.log (q z) + r z l * Real.log (d l) := by
    rcases (hd l).eq_or_lt with h | h
    · simp [support z l h.symm]
    rw [Real.log_mul (hq z).ne' h.ne',mul_add]
  simp_rw [he,sum_add_distrib]
  rw [sum_comm (f := fun z l => r z l * Real.log (d l))]
  simp_rw [← sum_mul,row,col]
  unfold entropy
  ring

theorem spectral_loss [DecidableEq k] [Nonempty k]
    (x : Bool × k → AB a b) {d : j → ℝ} {U : Bool × k → j → ℂ}
    (h : Spectrum (gram x) d U) {p : ℝ} {t : k → ℝ}
    (hp : 0 < p) (half : p < 1/2) (ht : ∀ l, 0 < t l)
    (ht1 : ∑ l, t l = 1) (hd : ∑ l, d l = 1)
    (qdiag : ∀ q, (left (gram x) q q).re = prob p q)
    (cdiag : ∀ l, (right (gram x) l l).re = t l)
    (f : i → H a) (g : i → H b)
    (sep : residual x = residual (fun l => pureVec (f l) (g l)))
    {loss key reg er : ℝ} (rate : loss ≤ key) (publishedKeyBound : key ≤ reg)
    (oneCopy : reg ≤ er)
    (r : Bool → j → ℝ)
    (row : ∀ q, ∑ l, r q l = prob p q)
    (col : ∀ l, ∑ q, r q l = d l)
    (support : ∀ q l, d l = 0 → r q l = 0)
    (base : er ≤ -(∑ q, ∑ l, r q l * Real.log (prob p q*d l)) - entropy t)
    (data : Independent x p t → Trials (a × b) (fun l => x (true,l)) p
      (entropy (prob p) + entropy d - entropy t) er) :
    loss ≤ er ∧ er ≤ 2*entropy (prob p) ∧
      (er = 2*entropy (prob p) → StructureAt x p) ∧
      (loss = 2*entropy (prob p) → StructureAt x p) := by
  have hq (q) : 0 < prob p q := by unfold prob; split <;> linarith
  rw [product_cost _ _ _ hq h.pos row col support] at base
  obtain ⟨nn,zero⟩ := information x h hp half ht ht1 hd qdiag cdiag
  refine physical_loss x t f g hp half ht (sep_form _ _ sep) rate publishedKeyBound
    oneCopy (by linarith) nn zero ?_
  intro ind
  rw [show 2*entropy (prob p) - (entropy (prob p) + entropy t - entropy d) =
      entropy (prob p) + entropy d - entropy t by ring]
  refine trial_estimate hp ?_ (data ind)
  intro l he
  have hc := col_norm ind (true,l)
  change x (true,l) = 0 at he
  rw [he,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hc
  change 0 = p * t l at hc
  exact (ne_of_gt (mul_pos hp (ht l))) hc.symm

theorem continuous_xlog : Continuous (fun x : ℝ => x * Real.log x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
    have lim : Tendsto (fun z : ℝ => 2 * Real.sqrt |z|) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const.mul (Real.continuous_sqrt.comp continuous_id.abs) :
        Continuous (fun z : ℝ => 2 * Real.sqrt |z|)).tendsto 0
    refine squeeze_zero' (Eventually.of_forall fun z => norm_nonneg _) ?_ lim
    have small : ∀ᶠ z : ℝ in 𝓝 0, |z| < 1 :=
      (continuous_id.abs.tendsto 0).eventually (gt_mem_nhds (by simp))
    refine small.mono ?_
    intro z hz
    change |z| < 1 at hz
    simp only [zero_mul,sub_zero,Real.norm_eq_abs,abs_mul]
    rw [← Real.log_abs,abs_of_nonpos (Real.log_nonpos (abs_nonneg z) hz.le)]
    by_cases h : z = 0
    · simp [h]
    have hp := abs_pos.mpr h
    let s := Real.sqrt |z|
    have hs : 0 < s := Real.sqrt_pos.mpr hp
    have e : s^2 = |z| := Real.sq_sqrt hp.le
    have t := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
    rw [Real.log_inv] at t
    have q := mul_le_mul_of_nonneg_left t hs.le
    rw [mul_sub,mul_inv_cancel₀ hs.ne'] at q
    rw [← e,Real.log_pow,Real.sqrt_sq hs.le]
    push_cast
    change s^2 * -(2*Real.log s) ≤ 2*s
    nlinarith [mul_le_mul_of_nonneg_left q hs.le]
  · exact continuousAt_id.mul (continuousAt_id.log hx)

theorem continuous_entropy : Continuous (entropy (i := i)) := by
  unfold entropy
  exact (continuous_finset_sum _ (fun l _ => continuous_xlog.comp (continuous_apply l))).neg

/-- Uniform margin on a bounded model with continuous constraints. The
state includes spectral witnesses, so no eigenvalue ordering is required. -/
theorem model_gap {X J : Type} [TopologicalSpace X]
    {K : Set X} (compact : IsCompact K)
    (er : X → ℝ) (ceiling : ℝ)
    (eig : X → i → ℝ) (he : Continuous eig)
    (w : J → X → j → ℝ) (d : J → j → ℝ) (c : ℝ)
    (hw : ∀ q l, Continuous (fun x => w q x l))
    (strict : ∀ x ∈ K, er x < ceiling)
    (bound : ∀ x ∈ K,
      ∀ q r, 0 < r → r < 1 →
      er x ≤ mixedCost (w q x) (d q) (-entropy (eig x)) c r)
    (infimum : ∀ x ∈ K,
      ∀ t, er x < t → ∃ q, (∀ l, d q l = 0 → w q x l = 0) ∧
        mixedCost (w q x) (d q) (-entropy (eig x)) c 0 < t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, er x ≤ ceiling - ε := by
  classical
  let cost := fun (q : J × Set.Ioo (0:ℝ) 1) (x : X) =>
    mixedCost (w q.1 x) (d q.1) (-entropy (eig x)) c q.2
  refine uniform_gap compact er cost ceiling strict ?_ ?_ ?_
  · intro q
    exact (continuous_entropy.comp he).neg.sub
      (continuous_finset_sum _ (fun l _ => (hw q.1 l).mul continuous_const))
  · intro x hx q
    exact bound x hx q.1 q.2 q.2.property.1 q.2.property.2
  · intro x hx t ht
    obtain ⟨q,hs,hq⟩ := infimum x hx t ht
    obtain ⟨r,hr,hr',e⟩ := approx_cost _ _ _ _ _ hs hq
    exact ⟨(q,⟨r,hr,hr'⟩),e⟩

theorem gram_psd (x : i → AB a b) : (gram x).PosSemidef := by
  let M : Matrix i (a × b) ℂ := fun l z => x l z
  have he : gram x = M * Mᴴ := by
    ext z w
    simp [gram,left,pure,amp,M,Matrix.mul_apply,Complex.star_def]
  rw [he]
  exact Matrix.posSemidef_self_mul_conjTranspose M

theorem spectrum_exists (M : Matrix i i ℂ) (h : M.PosSemidef) :
    ∃ (d : i → ℝ) (U : i → i → ℂ), Spectrum M d U := by
  let V := h.1.eigenvectorUnitary
  let U : Matrix i i ℂ := V.val
  refine ⟨h.1.eigenvalues,U,h.eigenvalues_nonneg,?_,?_,?_⟩
  · intro z w
    have e : U * Uᴴ = 1 := V.property.2
    simpa [Matrix.mul_apply,Matrix.one_apply,Complex.star_def] using
      congrArg (fun A : Matrix i i ℂ => A z w) e
  · intro l
    have e : Uᴴ * U = 1 := V.property.1
    apply Complex.ofReal_injective
    have he := congrArg (fun A : Matrix i i ℂ => A l l) e
    simpa [Matrix.mul_apply,Complex.star_def,mul_comm,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Complex.ofReal_sum] using he
  · intro z w
    have e : M = U * Matrix.diagonal (fun l => (h.1.eigenvalues l : ℂ)) * Uᴴ :=
      h.1.spectral_theorem
    conv_lhs => rw [e,Matrix.mul_apply]
    apply sum_congr rfl
    intro l _
    rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply,Complex.star_def]
    ring

theorem spectral_trace {M : Matrix i i ℂ} {d : j → ℝ} {U : i → j → ℂ}
    (h : Spectrum M d U) : M.trace.re = ∑ l, d l := by
  simp only [Matrix.trace,Matrix.diag_apply,Complex.re_sum,h.diag]
  rw [sum_comm]
  simp_rw [← sum_mul,h.col,one_mul]

theorem purification (M : Matrix i i ℂ) (h : M.PosSemidef) (tr : M.trace = 1) :
    ∃ (ψ : i × i → ℂ), right (pure ψ) = M ∧ ∑ z, ‖ψ z‖^2 = 1 := by
  obtain ⟨d,U,hd⟩ := spectrum_exists M h
  let ψ := fun z : i × i => (Real.sqrt (d z.1) : ℂ) * U z.2 z.1
  refine ⟨ψ,?_,?_⟩
  · ext z w
    rw [hd.decomp]
    apply sum_congr rfl
    intro l _
    change ψ (l,z)*conj (ψ (l,w)) = _
    dsimp only [ψ]
    rw [map_mul,Complex.conj_ofReal]
    have he : (Real.sqrt (d l) : ℂ)^2 = (d l : ℂ) := by
      rw [← Complex.ofReal_pow,Real.sq_sqrt (hd.pos l)]
    linear_combination U z l * conj (U w l) * he
  · rw [Fintype.sum_prod_type,← show M.trace.re = 1 by rw [tr,Complex.one_re],spectral_trace hd]
    refine sum_congr rfl fun l _ => ?_
    simp only [ψ,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      Real.sq_sqrt (hd.pos l),← mul_sum,hd.col,mul_one]

/-- Spectral coordinates of the perturbed AB block. -/
def Block (x : i → AB a b) (p : ℝ) (z : AB a b)
    (B : OrthonormalBasis (a × b) ℂ (AB a b)) (β : a × b → ℝ) :=
  ∀ v w : AB a b,
    ∑ l, (β l : ℂ) * (conj (B.repr v l) * B.repr w l) =
    (p : ℂ) * ∑ l, (inner v (x l) : ℂ) * (inner (x l) w : ℂ) +
      (inner v z : ℂ) * (inner z w : ℂ)

theorem bilinear (x : i → AB a b) (v w : AB a b) :
    (star (fun l => v l)) ⬝ᵥ ((residual x) *ᵥ (fun l => w l)) =
    ∑ l, (inner v (x l) : ℂ) * (inner (x l) w : ℂ) := by
  simp only [Matrix.dotProduct,Matrix.mulVec,residual,right,pure,amp,
    EuclideanSpace.inner_eq_star_dotProduct,Matrix.dotProduct,sum_mul,mul_sum]
  conv_lhs =>
    arg 2; ext z; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  refine sum_congr rfl fun t _ => ?_
  simp [Complex.star_def]
  ring

theorem block_exists (x : i → AB a b) (p : ℝ) (z : AB a b) :
    ∃ B β, Block x p z B β := by
  classical
  let A := residual x
  let C := residual (fun _ : Unit => z)
  let M := (p : ℂ) • A + C
  have herm : M.IsHermitian := by
    have hA : Aᴴ = A := (residual_psd x).1
    have hC : Cᴴ = C := (residual_psd _).1
    unfold Matrix.IsHermitian
    dsimp only [M]
    rw [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,hA,hC,Complex.star_def,Complex.conj_ofReal]
  let B := herm.eigenvectorBasis
  let β := herm.eigenvalues
  refine ⟨B,β,?_⟩
  intro v w
  have test (u : AB a b) :
      (star (fun l => v l)) ⬝ᵥ (M *ᵥ (fun l => u l)) =
      (p : ℂ) * ∑ l, (inner v (x l) : ℂ) * (inner (x l) u : ℂ) +
        (inner v z : ℂ) * (inner z u : ℂ) := by
    dsimp only [M,A,C]
    rw [Matrix.add_mulVec,Matrix.dotProduct_add,bilinear (fun _ : Unit => z)]
    simp only [Fintype.sum_unique]
    rw [← bilinear x]
    simp only [Matrix.mulVec,Matrix.dotProduct,Matrix.smul_apply,smul_eq_mul,
      mul_assoc,← mul_sum]
    simp_rw [mul_left_comm _ (p : ℂ),← mul_sum]
  have eigen (l) :
      (p : ℂ) * ∑ m, (inner v (x m) : ℂ) * (inner (x m) (B l) : ℂ) +
        (inner v z : ℂ) * (inner z (B l) : ℂ) =
        (β l : ℂ) * (inner v (B l) : ℂ) := by
    rw [← test]
    have he := herm.mulVec_eigenvectorBasis l
    change M *ᵥ (fun m => B l m) = β l • (fun m => B l m) at he
    rw [he,EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Matrix.dotProduct,Pi.smul_apply,Complex.real_smul,mul_sum]
    exact sum_congr rfl fun m _ => mul_left_comm _ _ _
  conv_rhs => rw [← B.sum_repr w]
  simp only [inner_sum,inner_smul_right,mul_sum]
  rw [sum_comm (f := fun m l => (p : ℂ) * _),← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  have e := congrArg (fun c : ℂ => B.repr w l * c) (eigen l)
  simp only [mul_add,mul_sum] at e
  rw [B.repr_apply_apply v,inner_conj_symm]
  convert e.symm using 1
  · ring
  congr 1
  · exact sum_congr rfl fun m _ => by ring
  · ring

def pad (s : ℝ) := if 0 < s then s else 1

theorem coords (B : OrthonormalBasis (a × b) ℂ (AB a b)) (v w : AB a b) :
    ∑ l, conj (B.repr v l)*B.repr w l = (inner v w : ℂ) := by
  simp_rw [B.repr_apply_apply,inner_conj_symm,B.sum_inner_mul_inner]

theorem block_order {x : i → AB a b} {p : ℝ} {z : AB a b}
    {B : OrthonormalBasis (a × b) ℂ (AB a b)} {β : a × b → ℝ}
    (h : Block x p z B β) (hp : 0 < p) (f : a × b → ℂ) :
    ‖∑ l, conj (B.repr z l)*f l‖^2 ≤ ∑ l, β l * ‖f l‖^2 := by
  let v := B.repr.symm ((WithLp.equiv 2 _).symm f)
  have he (l) : B.repr v l = f l := by simp [v]
  have e := h v v
  have cc (w : AB a b) : (inner v w : ℂ)*inner w v =
      ((‖(inner w v : ℂ)‖^2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,inner_conj_symm,mul_comm]
  have sq (c : ℂ) : conj c*c = ((‖c‖^2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,mul_comm]
  simp_rw [he,cc,sq,← Complex.ofReal_mul,← Complex.ofReal_sum,
    ← Complex.ofReal_mul,← Complex.ofReal_add] at e
  have ee := Complex.ofReal_injective e
  rw [ee]
  have eq := coords B z v
  simp_rw [he] at eq
  rw [eq]
  exact le_add_of_nonneg_left (mul_nonneg hp.le (sum_nonneg fun _ _ => sq_nonneg _))

theorem block_update [DecidableEq k] (x : Bool × k → AB a b) {p : ℝ} {t : k → ℝ}
    (hp : 0 < p) (ind : Independent x p t)
    {B : OrthonormalBasis (a × b) ℂ (AB a b)} {β : a × b → ℝ}
    (v : AB a b) (r : ℝ) (h : Block x p ((r : ℂ) • v) B β) (l : k) :
    Update (pad ∘ β) (fun j => B.repr (normalizeCol x (true,l)) j)
      (fun j => B.repr ((r : ℂ) • v) j) (p*‖x (true,l)‖^2) r (‖v‖^2) := by
  classical
  let z := (r : ℂ) • v
  let u := normalizeCol x (true,l)
  have order := block_order h hp
  refine ⟨fun j => by simp only [Function.comp_apply,pad]; split <;> linarith,?_,?_,?_⟩
  · rw [← PiLp.norm_sq_eq_of_L2,LinearIsometryEquiv.norm_map,norm_smul,
      Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  · intro j
    rw [coords]
    have he := h (B j) u
    have hh (m : Bool × k) : (inner (x m) u : ℂ) =
        if m = (true,l) then (‖x (true,l)‖ : ℂ)⁻¹ * (weight p t (true,l) : ℂ) else 0 := by
      dsimp only [u,normalizeCol]
      rw [inner_smul_right,ind]
      split_ifs with e
      · rw [e]
      · simp
    simp_rw [hh] at he
    have hj (m) : B.repr (B j) m = if m = j then 1 else 0 := by
      rw [B.repr_apply_apply,orthonormal_iff_ite.mp B.orthonormal]
    simp only [hj,apply_ite,map_one,map_zero,ite_mul,mul_ite,one_mul,zero_mul,mul_zero,
      sum_ite_eq',sum_ite_eq,mem_univ,if_true] at he
    have eig : ((β j - p*‖x (true,l)‖^2 : ℝ) : ℂ)*B.repr u j =
        B.repr z j * (inner z u : ℂ) := by
      rw [Complex.ofReal_sub,Complex.ofReal_mul,col_norm ind]
      rw [B.repr_apply_apply z]
      rw [B.repr_apply_apply u] at he ⊢
      dsimp only [u,z,normalizeCol] at he ⊢
      simp only [inner_smul_right] at he ⊢
      linear_combination he
    by_cases hjp : 0 < β j
    · simpa only [Function.comp_apply,pad,if_pos hjp] using eig
    have bnd := order (fun m => if m = j then 1 else 0)
    simp [apply_ite] at bnd
    have hz : B.repr z j = 0 := norm_eq_zero.mp (by
      change ‖B.repr z j‖^2 ≤ β j at bnd
      nlinarith [norm_nonneg (B.repr z j)])
    rw [hz,zero_mul] at eig
    by_cases hx : x (true,l) = 0
    · simp [normalizeCol,hx]
    have hn : β j - p*‖x (true,l)‖^2 ≠ 0 := by
      exact (sub_neg.mpr ((le_of_not_gt hjp).trans_lt
        (mul_pos hp (sq_pos_of_pos (norm_pos_iff.mpr hx))))).ne
    have hu := (mul_eq_zero.mp eig).resolve_left (Complex.ofReal_ne_zero.mpr hn)
    change _ * B.repr u j = B.repr z j * _
    rw [hu,hz,mul_zero,zero_mul]
  · intro f
    refine (order f).trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    simp only [Function.comp_apply,pad]
    split <;> linarith

/-- The variational inequality for the normalized product addition.
In the spectral formula log 1 replaces log 0 on the kernel. -/
def Feasible (x : Bool × k → AB a b) (p base er : ℝ) :=
  ∀ (f : H a) (g : H b) (r : ℝ), 0 < r →
    let v := pureVec f g
    ∀ B β, Block x p ((r : ℂ) • v) B β →
      er ≤ base + Real.log (1+r^2*‖v‖^2) -
        gain (fun l => x (true,l)) p (pad ∘ β)
          (fun l j => B.repr (normalizeCol x (true,l)) j)

theorem trials_of_feasible [DecidableEq k] (x : Bool × k → AB a b)
    {p base er : ℝ} {t : k → ℝ} (hp : 0 < p) (ind : Independent x p t)
    (feas : Feasible x p base er) :
    Trials (a × b) (fun l => x (true,l)) p base er := by
  intro f g r hr
  let v := pureVec f g
  let z := (r : ℂ) • v
  obtain ⟨B,β,h⟩ := block_exists x p z
  refine ⟨pad ∘ β,fun l j => B.repr (normalizeCol x (true,l)) j,
    fun j => B.repr z j,block_update x hp ind v r h,?_,feas f g r hr B β h⟩
  intro l
  rw [coords]
  by_cases he : x (true,l) = 0
  · simp [he]
  have hn := norm_pos_iff.mpr he
  dsimp only [z,normalizeCol]
  rw [inner_smul_left,inner_smul_right,norm_mul,RCLike.norm_conj,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hr,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hn,← inner_conj_symm (x (true,l)) v,RCLike.norm_conj]
  dsimp only [v]
  field_simp
  ring

def joint (d : j → ℝ) (U : Bool × k → j → ℂ) (q : Bool) (l : j) :=
  ∑ m, ‖U (q,m) l‖^2 * d l

def initialCost (p : ℝ) (t : k → ℝ) (d : j → ℝ) (U : Bool × k → j → ℂ) :=
  -(∑ q, ∑ l, joint d U q l * Real.log (prob p q*d l)) - entropy t

/-- Only variational cost comparisons are needed on the entanglement side.
The entropy and rank deductions do not assume independence, spectral moments,
a product span, or any bound on the overlaps. -/
theorem qubit_loss [DecidableEq k] [Nonempty k]
    (x : Bool × k → AB a b) {p : ℝ} {t : k → ℝ}
    (hp : 0 < p) (half : p < 1/2) (ht : ∀ l, 0 < t l)
    (qdiag : ∀ q, (left (gram x) q q).re = prob p q)
    (cdiag : ∀ l, (right (gram x) l l).re = t l)
    (f : i → H a) (g : i → H b)
    (sep : residual x = residual (fun l => pureVec (f l) (g l)))
    {loss key reg er : ℝ} (rate : loss ≤ key) (publishedKeyBound : key ≤ reg)
    (oneCopy : reg ≤ er)
    (variational : ∀ (d : Bool × k → ℝ) U, Spectrum (gram x) d U →
      er ≤ initialCost p t d U ∧
      (Independent x p t → Feasible x p (initialCost p t d U) er)) :
    loss ≤ er ∧ er ≤ 2*entropy (prob p) ∧
      (er = 2*entropy (prob p) → StructureAt x p) ∧
      (loss = 2*entropy (prob p) → StructureAt x p) := by
  obtain ⟨d,U,h⟩ := spectrum_exists _ (gram_psd x)
  have tr : (gram x).trace.re = 1 := by
    simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,Complex.re_sum]
    simp only [left,Complex.re_sum] at qdiag
    simp [qdiag,Fintype.sum_bool,prob]
  have ht1 : ∑ l, t l = 1 := by
    simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,Complex.re_sum] at tr
    simp only [right,Complex.re_sum] at cdiag
    rw [sum_comm] at tr
    simpa only [cdiag] using tr
  have row (q) : ∑ l, joint d U q l = prob p q := by
    unfold joint
    rw [sum_comm]
    simpa only [left,Complex.re_sum,h.diag] using qdiag q
  have col (l) : ∑ q, joint d U q l = d l := by
    unfold joint
    rw [← Fintype.sum_prod_type (fun z : Bool × k => ‖U z l‖^2*d l),← sum_mul,h.col,one_mul]
  have support (q l) (e : d l = 0) : joint d U q l = 0 := by simp [joint,e]
  obtain ⟨base,trial⟩ := variational d U h
  refine spectral_loss x h hp half ht ht1 ((spectral_trace h).symm.trans tr)
    qdiag cdiag f g sep rate publishedKeyBound oneCopy _ row col support base ?_
  intro ind
  have eq : initialCost p t d U = entropy (prob p) + entropy d - entropy t := by
    unfold initialCost
    rw [product_cost _ _ _ (by intro q; unfold prob; split <;> linarith) h.pos row col support]
  rw [← eq]
  exact trials_of_feasible x hp ind (trial ind)

open FiniteDimensional

theorem local_supports (x : i → AB a b) (f : j → H a) (g : j → H b)
    (sep : residual x = residual (fun l => pureVec (f l) (g l))) :
    ∃ (L : Submodule ℂ (H a)) (R : Submodule ℂ (H b)),
      finrank ℂ L ≤ finrank ℂ (supp x) ∧ finrank ℂ R ≤ finrank ℂ (supp x) ∧
      supp x ≤ Submodule.span ℂ {z | ∃ u ∈ L, ∃ v ∈ R, z = pureVec u v} := by
  classical
  obtain ⟨s,fs,u,v,e,_,hc⟩ := product_basis x f g (sep_form _ _ sep)
  refine ⟨Submodule.span ℂ (Set.range u),Submodule.span ℂ (Set.range v),?_,?_,?_⟩
  · rw [← hc]; exact finrank_range_le_card u
  · rw [← hc]; exact finrank_range_le_card v
  rw [e]
  apply Submodule.span_mono
  rintro _ ⟨l,rfl⟩
  exact ⟨u l,Submodule.subset_span ⟨l,rfl⟩,v l,Submodule.subset_span ⟨l,rfl⟩,rfl⟩

theorem continuous_residual : Continuous (residual (a := a) (b := b) (i := i)) := by
  apply continuous_matrix
  intro z w
  exact continuous_finset_sum _ (fun l _ =>
    ((EuclideanSpace.proj z).continuous.comp (continuous_apply l)).mul
      (Complex.continuous_conj.comp ((EuclideanSpace.proj w).continuous.comp
        (continuous_apply l))))

def products (u : (i → H a) × (i → H b)) :=
  residual (fun l => pureVec (u.1 l) (u.2 l))

theorem continuous_products : Continuous (products (a := a) (b := b) (i := i)) := by
  apply continuous_matrix
  rintro ⟨z,w⟩ ⟨s,t⟩
  have hc (z : a) (w : b) (l : i) :
      Continuous (fun u : (i → H a) × (i → H b) => pureVec (u.1 l) (u.2 l) (z,w)) := by
    simp_rw [pure_apply]
    exact ((EuclideanSpace.proj z).continuous.comp ((continuous_apply l).comp
      continuous_fst)).mul ((EuclideanSpace.proj w).continuous.comp
        ((continuous_apply l).comp continuous_snd))
  exact continuous_finset_sum _ fun l _ =>
    (hc z w l).mul (Complex.continuous_conj.comp (hc s t l))

theorem continuous_gram : Continuous (gram (a := a) (b := b) (i := i)) := by
  apply continuous_matrix
  intro z w
  simp_rw [gram_entry]
  exact (continuous_apply w).inner (continuous_apply z)

def model (a b k : Type) [DecidableEq k] [Fintype a] [Fintype b] [Fintype k]
    (M L : ℕ) (p : ℝ) : Set (Bool × k → AB a b) :=
  Metric.closedBall 0 1 ∩
  {x | left (gram x) = Matrix.diagonal (fun q => (prob p q : ℂ))} ∩
  {x | right (gram x) = Matrix.diagonal (fun l => right (gram x) l l)} ∩
  (residual ⁻¹' (residual '' Metric.closedBall (0 : Fin M → AB a b) 1)) ∩
  (residual ⁻¹' (products '' Metric.closedBall (0 : (Fin L → H a) × (Fin L → H b)) 1))

theorem compact_model [DecidableEq k] (M L : ℕ) (p : ℝ) :
    IsCompact (model a b k M L p) := by
  have hl : Continuous (fun x : Bool × k → AB a b => left (gram x)) :=
    continuous_matrix fun q r => continuous_finset_sum _ fun l _ =>
      continuous_gram.matrix_elem (q,l) (r,l)
  have hr : Continuous (fun x : Bool × k → AB a b => right (gram x)) :=
    continuous_matrix fun l m => continuous_finset_sum _ fun q _ =>
      continuous_gram.matrix_elem (q,l) (q,m)
  have hd : Continuous (fun x : Bool × k → AB a b =>
      Matrix.diagonal (fun l => right (gram x) l l)) := by
    apply continuous_matrix
    intro l m
    by_cases h : l = m
    · simp only [h,Matrix.diagonal_apply_eq]
      exact hr.matrix_elem m m
    · simp only [Matrix.diagonal_apply_ne _ h]
      exact continuous_const
  refine ((((isCompact_closedBall _ _).inter_right (isClosed_eq hl continuous_const)).inter_right
    (isClosed_eq hr hd)).inter_right ?_).inter_right ?_
  · exact (((isCompact_closedBall _ _).image continuous_residual).isClosed.preimage
      continuous_residual)
  · exact (((isCompact_closedBall _ _).image continuous_products).isClosed.preimage
      continuous_residual)

theorem model_rank [DecidableEq k] {M L : ℕ} {p : ℝ} {x : Bool × k → AB a b}
    (hx : x ∈ model a b k M L p) : finrank ℂ (supp x) ≤ M := by
  obtain ⟨y,_,hy⟩ := hx.1.2
  rw [equal_support x y (sep_form _ _ hy.symm)]
  simpa only [Fintype.card_fin] using (finrank_range_le_card (R := ℂ) y)

def env (x : Bool × k → AB a b) (l : k) := (right (gram x) l l).re

theorem env_sum (x : Bool × k → AB a b) (l : k) :
    env x l = ∑ q, ‖x (q,l)‖^2 := by
  simp only [env,right,Complex.re_sum,gram_entry,inner_self_eq_norm_sq_to_K,
    ← Complex.ofReal_pow,Complex.ofReal_re]
  exact sum_congr rfl fun q _ => by change ((‖x (q,l)‖ : ℂ)^2).re = _; rw [← Complex.ofReal_pow,Complex.ofReal_re]

abbrev Active (x : Bool × k → AB a b) := {l : k // 0 < env x l}

def trim (x : Bool × k → AB a b) (z : Bool × Active x) := x (z.1,z.2.val)

theorem inactive (x : Bool × k → AB a b) {l : k} (h : ¬ 0 < env x l) (q : Bool) :
    x (q,l) = 0 := by
  rw [env_sum] at h
  have hn := single_le_sum (f := fun q => ‖x (q,l)‖^2)
    (fun q _ => sq_nonneg _) (mem_univ q)
  by_contra he
  exact h ((sq_pos_of_pos (norm_pos_iff.mpr he)).trans_le hn)

theorem trim_residual (x : Bool × k → AB a b) :
    residual (trim x) = residual x := by
  ext z w
  simp only [residual,right,pure,amp,Fintype.sum_prod_type,trim]
  refine sum_congr rfl fun q _ => ?_
  apply Fintype.sum_of_injective (fun m : Active x => m.val) Subtype.val_injective _ (fun l => x (q,l) z * conj (x (q,l) w)) _ (fun _ => rfl)
  intro l hl
  have hn : ¬ 0 < env x l := fun e => hl ⟨⟨l,e⟩,rfl⟩
  simp [inactive x hn]

theorem trim_qubit (x : Bool × k → AB a b) :
    left (gram (trim x)) = left (gram x) := by
  ext z w
  simp only [left,gram_entry,trim]
  apply Fintype.sum_of_injective (fun m : Active x => m.val) Subtype.val_injective _ (fun l => (inner (x (w,l)) (x (z,l)) : ℂ)) _ (fun _ => rfl)
  intro l hl
  have hn : ¬ 0 < env x l := fun e => hl ⟨⟨l,e⟩,rfl⟩
  simp [inactive x hn]

def Comparisons [DecidableEq k] (x : Bool × k → AB a b) (p er : ℝ) :=
  ∀ (d : Bool × Active x → ℝ) U, Spectrum (gram (trim x)) d U →
    let t := fun l : Active x => env x l.val
    er ≤ initialCost p t d U ∧
    (Independent (trim x) p t → Feasible (trim x) p (initialCost p t d U) er)

theorem model_strict [DecidableEq k] {M L : ℕ} {p er : ℝ}
    (hp : 0 < p) (half : p < 1/2) (low : (M : ℝ) ≤ 3/p-4)
    {x : Bool × k → AB a b} (hx : x ∈ model a b k M L p)
    (comp : Comparisons x p er) : er < 2*entropy (prob p) := by
  classical
  have hq (q) : (left (gram (trim x)) q q).re = prob p q := by
    rw [trim_qubit,hx.1.1.1.2,Matrix.diagonal_apply_eq,Complex.ofReal_re]
  haveI : Nonempty (Active x) := by
    by_contra hn
    haveI : IsEmpty (Active x) := not_nonempty_iff.mp hn
    have e := hq true
    simp [left,prob] at e
    linarith
  have hc (l : Active x) : (right (gram (trim x)) l l).re = env x l.val := by
    change env (trim x) l = _
    rw [env_sum,env_sum]
    rfl
  obtain ⟨fg,_,hs⟩ := hx.2
  have eq := trim_residual x
  have h := qubit_loss (trim x) hp half (fun l : Active x => l.property)
    hq hc fg.1 fg.2 (eq.trans hs.symm) (le_refl er) (le_refl er) (le_refl er) comp
  refine rank_exclusion _ h.2.1 h.2.2.1 ?_
  rw [equal_support _ _ (sep_form _ _ eq)]
  exact (Nat.cast_le.mpr (model_rank hx)).trans low

/-- Input weight on a fixed QAB vector after tracing out C. -/
def diagonalWeight (w : Bool × (a × b) → ℂ) (x : Bool × k → AB a b) :=
  ∑ l, ‖∑ z : Bool × (a × b), conj (w z) * x (z.1,l) z.2‖^2

theorem continuous_weight (w : Bool × (a × b) → ℂ) :
    Continuous (diagonalWeight (k := k) w) := by
  exact continuous_finset_sum _ fun l _ =>
    (continuous_finset_sum _ fun z _ =>
      continuous_const.mul ((EuclideanSpace.proj z.2).continuous.comp
        (continuous_apply (z.1,l)))).norm.pow 2

theorem qubit_uniform [DecidableEq k] {M L : ℕ} {p : ℝ} {J : Type}
    (hp : 0 < p) (half : p < 1/2) (low : (M : ℝ) ≤ 3/p-4)
    (er : (Bool × k → AB a b) → ℝ)
    (V : J → j → Bool × (a × b) → ℂ) (d : J → j → ℝ) (c : ℝ)
    (comp : ∀ x ∈ model a b k M L p, Comparisons x p (er x))
    (bound : ∀ x ∈ model a b k M L p, ∀ q r, 0 < r → r < 1 →
      er x ≤ mixedCost (fun l => diagonalWeight (V q l) x) (d q) (-entropy (env x)) c r)
    (infimum : ∀ x ∈ model a b k M L p, ∀ t, er x < t →
      ∃ q, (∀ l, d q l = 0 → diagonalWeight (V q l) x = 0) ∧
        mixedCost (fun l => diagonalWeight (V q l) x) (d q) (-entropy (env x)) c 0 < t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ model a b k M L p, er x ≤ 2*entropy (prob p) - ε := by
  have he : Continuous (env (a := a) (b := b) (k := k)) :=
    continuous_pi fun l => Complex.continuous_re.comp
      (continuous_finset_sum _ fun q _ => continuous_gram.matrix_elem (q,l) (q,l))
  exact model_gap (compact_model _ _ _) er _ env he
    (fun q x l => diagonalWeight (V q l) x) d c
    (fun q l => continuous_weight (V q l))
    (fun x hx => model_strict hp half low hx (comp x hx)) bound infimum

#print axioms gram_entry
#print axioms residual_psd
#print axioms residual_trace
#print axioms quadratic_eq
#print axioms sep_form
#print axioms successive_trace
#print axioms klein_strict
#print axioms klein_nonneg
#print axioms Spectrum.row
#print axioms Spectrum.diag
#print axioms gap_identity
#print axioms gap_zero
#print axioms info_identity
#print axioms information
#print axioms log_minorant
#print axioms inv_tangent
#print axioms spectral_gain
#print axioms update_moments
#print axioms trial_estimate
#print axioms compact_locus
#print axioms white_noise
#print axioms approx_cost
#print axioms product_cost
#print axioms spectral_loss
#print axioms continuous_xlog
#print axioms continuous_entropy
#print axioms model_gap
#print axioms gram_psd
#print axioms spectrum_exists
#print axioms spectral_trace
#print axioms purification
#print axioms bilinear
#print axioms block_exists
#print axioms coords
#print axioms block_order
#print axioms block_update
#print axioms trials_of_feasible
#print axioms qubit_loss
#print axioms local_supports
#print axioms continuous_residual
#print axioms continuous_products
#print axioms continuous_gram
#print axioms compact_model
#print axioms model_rank
#print axioms env_sum
#print axioms inactive
#print axioms trim_residual
#print axioms trim_qubit
#print axioms model_strict
#print axioms continuous_weight
#print axioms qubit_uniform
end Pencil.Bridges
