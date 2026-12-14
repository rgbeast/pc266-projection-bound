import StageD

/-! The qubit-loss application. See Physical.md for the input conventions. -/
noncomputable section
namespace Pencil.Physical
open Finset Complex FiniteDimensional Pencil.StageD Pencil.StageC Pencil.StageA
open scoped ComplexConjugate InnerProductSpace Matrix
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {a b k i : Type} [Fintype a] [Fintype b] [Fintype k] [Fintype i]
abbrev AB (a b : Type) [Fintype a] [Fintype b] := H (a × b)

/-- The two columns of the qubit are grouped by purifier index.
The column x (q,l) is the AB amplitude of |q,l⟩ in a purification. -/
def sector (x : Bool × k → AB a b) (q : Bool) :=
  Submodule.span ℂ (Set.range fun l => x (q,l))

def supp (x : i → AB a b) := Submodule.span ℂ (Set.range x)

def weight (p : ℝ) (t : k → ℝ) (z : Bool × k) :=
  (if z.1 then p else 1-p) * t z.2

def Independent [DecidableEq k] (x : Bool × k → AB a b) (p : ℝ) (t : k → ℝ) :=
  ∀ z w, (inner (x z) (x w) : ℂ) =
    if z = w then (weight p t z : ℂ) else 0

def normalizeCol (x : i → AB a b) (z : i) :=
  (‖x z‖ : ℂ)⁻¹ • x z

theorem col_norm [DecidableEq k] {x : Bool × k → AB a b} {p : ℝ} {t : k → ℝ}
    (ind : Independent x p t) (z : Bool × k) :
    ‖x z‖^2 = weight p t z := by
  have e := ind z z
  rw [if_pos rfl,inner_self_eq_norm_sq_to_K] at e
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact e

theorem normalized [DecidableEq k] {x : Bool × k → AB a b} {p : ℝ} {t : k → ℝ}
    (ind : Independent x p t) (hp : 0 < p) (hhalf : p < 1/2)
    (ht : ∀ l, 0 < t l) :
    Orthonormal ℂ (normalizeCol x) := by
  classical
  rw [orthonormal_iff_ite]
  intro z w
  unfold normalizeCol
  rw [inner_smul_left,inner_smul_right,ind]
  split_ifs with h
  · subst w
    have hz : 0 < weight p t z := by
      unfold weight
      exact mul_pos (by split <;> linarith) (ht _)
    have hn : ‖x z‖ ≠ 0 := by
      have e := col_norm ind z
      intro he
      rw [he] at e
      nlinarith
    rw [← col_norm ind z,Complex.ofReal_pow,map_inv₀,Complex.conj_ofReal]
    have hn' := Complex.ofReal_ne_zero.mpr hn
    field_simp
    ring
  · simp

theorem same_span (x : i → AB a b) :
    supp (normalizeCol x) = supp x := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    by_cases h : x j = 0
    · rw [h]; exact Submodule.zero_mem _
    have hz := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
    have he : x j = (‖x j‖ : ℂ) • normalizeCol x j := by
      rw [normalizeCol,smul_smul,mul_inv_cancel₀ hz,one_smul]
    exact he.symm ▸ (Submodule.smul_mem (supp (normalizeCol x)) (‖x j‖ : ℂ)
      (Submodule.subset_span ⟨j,rfl⟩))

theorem sector_orthonormal {x : Bool × k → AB a b}
    (h : Orthonormal ℂ (normalizeCol x)) (q : Bool) :
    Orthonormal ℂ (normalizeCol (fun l => x (q,l))) :=
  h.comp (fun l => (q,l)) (by intro j l e; exact congrArg Prod.snd e)

theorem span_size {x : i → AB a b} (h : Orthonormal ℂ (normalizeCol x)) :
    finrank ℂ (supp x) = Fintype.card i := by
  rw [← same_span x]
  exact finrank_span_eq_card h.linearIndependent

theorem sector_size {x : Bool × k → AB a b} (h : Orthonormal ℂ (normalizeCol x))
    (q : Bool) : finrank ℂ (sector x q) = Fintype.card k :=
  span_size (x := fun l => x (q,l)) (sector_orthonormal h q)

theorem support_size {x : Bool × k → AB a b} (h : Orthonormal ℂ (normalizeCol x)) :
    finrank ℂ (supp x) = 2 * Fintype.card k := by
  rw [span_size h,Fintype.card_prod,Fintype.card_bool]

theorem sector_le (x : Bool × k → AB a b) (q : Bool) :
    sector x q ≤ supp x := by
  apply Submodule.span_mono
  rintro _ ⟨l,rfl⟩
  exact ⟨(q,l),rfl⟩

theorem orth_span (x : i → AB a b) (v : AB a b) :
    v ∈ (supp x)ᗮ ↔ ∀ j, (inner (x j) v : ℂ) = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun h j => h _ (Submodule.subset_span ⟨j,rfl⟩), fun h y hy => ?_⟩
  change y ∈ Submodule.span ℂ (Set.range x) at hy
  refine Submodule.span_induction (p := fun z => (inner z v : ℂ) = 0) hy ?_ ?_ ?_ ?_
  · rintro _ ⟨j,rfl⟩; exact h j
  · simp
  · intro z w hz hw; rw [inner_add_left,hz,hw,add_zero]
  · intro r z hz; rw [inner_smul_left,hz,mul_zero]

theorem sectors_orthogonal [DecidableEq k] {x : Bool × k → AB a b}
    {p : ℝ} {t : k → ℝ} (ind : Independent x p t) :
    sector x false ≤ (sector x true)ᗮ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  change x (false,l) ∈ (supp (fun j => x (true,j)))ᗮ
  rw [orth_span]
  intro j
  simp [ind (true,j) (false,l)]

/-- Quadratic form of the sum of column projectors. For a separable
decomposition the positive weights are absorbed in the local vectors. -/
def density (x : i → AB a b) (v : AB a b) :=
  ∑ j, ‖(inner (x j) v : ℂ)‖^2

theorem kernel (x : i → AB a b) (v : AB a b) :
    density x v = 0 ↔ v ∈ (supp x)ᗮ := by
  rw [density,orth_span,sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)]
  simp

theorem equal_support (x : i → AB a b) (y : k → AB a b)
    (h : ∀ v, density x v = density y v) : supp x = supp y := by
  have he : (supp x)ᗮ = (supp y)ᗮ := by
    ext v
    rw [← kernel, ← kernel,h]
  rw [← (supp x).orthogonal_orthogonal,← (supp y).orthogonal_orthogonal,he]

theorem product_basis (x : k → AB a b) (u : i → H a) (v : i → H b)
    (sep : ∀ z, density x z = density (fun j => pureVec (u j) (v j)) z) :
    ∃ (s : Set (AB a b)) (_ : Fintype s) (f : s → H a) (g : s → H b),
      supp x = productSpan f g ∧
      LinearIndependent ℂ (fun j => pureVec (f j) (g j)) ∧
      Fintype.card s = finrank ℂ (supp x) := by
  classical
  let y := fun j => pureVec (u j) (v j)
  have he := equal_support x y sep
  obtain ⟨s,sub,hs,li⟩ := exists_linearIndependent ℂ (Set.range y)
  letI : Fintype s := ((Set.finite_range y).subset sub).fintype
  have lift (z : s) : ∃ j, y j = z.val := sub z.property
  choose j hj using lift
  refine ⟨s,inferInstance,fun z => u (j z),fun z => v (j z),?_⟩
  have eq : (fun z : s => pureVec (u (j z)) (v (j z))) = (Subtype.val : s → AB a b) :=
    funext hj
  unfold productSpan
  rw [eq,Subtype.range_coe,hs,he]
  refine ⟨rfl,li,?_⟩
  have hc := finrank_span_eq_card li
  rw [Subtype.range_coe,hs] at hc
  exact hc.symm

theorem parseval_sector (x : k → AB a b) (ho : Orthonormal ℂ x) (v : AB a b) :
    ‖project (supp x) v‖^2 = density x v := by
  classical
  have ep : project (supp x) v = ∑ l, (inner (x l) v : ℂ) • x l := by
    apply eq_orthogonalProjection_of_mem_orthogonal
    · exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨j,rfl⟩))
    · rw [orth_span]
      intro j
      simp [inner_sub_right,inner_sum,inner_smul_right,orthonormal_iff_ite.mp ho]
  apply Complex.ofReal_injective
  rw [← expectation,ep,inner_sum,density,Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [inner_smul_right,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,inner_conj_symm]

open Filter Topology
/-- Lower estimate for the log gain at a positive cutoff r. -/
def tailGain (y : k → AB a b) (p : ℝ) (v : AB a b) (r : ℝ) :=
  ∑ j, ‖(inner (y j) v : ℂ)‖^2 / (p * ‖y j‖^2 + r)

theorem tail_limit (y : k → AB a b) (p : ℝ) (hp : 0 < p)
    (hy : ∀ j, y j ≠ 0) (v : AB a b) :
    Tendsto (tailGain y p v) (𝓝[>] 0) (𝓝 (density (normalizeCol y) v / p)) := by
  unfold density
  rw [Finset.sum_div]
  apply tendsto_finset_sum
  intro j _
  have hn := norm_pos_iff.mpr (hy j)
  have he : ‖(inner (normalizeCol y j) v : ℂ)‖^2 / p =
      ‖(inner (y j) v : ℂ)‖^2 / (p*‖y j‖^2+0) := by
    rw [normalizeCol,inner_smul_left,norm_mul,RCLike.norm_conj,norm_inv,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn]
    field_simp
    ring_nf
    simp
  rw [he]
  exact tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds))
    (by positivity)

/-- Rho is represented by its columns, and the optimal comparison cost in nats
is base. At r > 0 add r^2 times a label-one product projector to the comparator.
The analytic input is the upper estimate on the cost of this particular trial. -/
def Trial (y : k → AB a b) (p base er : ℝ) :=
  ∀ (u : H a) (w : H b) (r : ℝ), 0 < r →
    let v := pureVec u w
    ∃ cost : ℝ, er ≤ cost ∧
      cost ≤ base + r^2 * ‖v‖^2 - r^2 * (tailGain y p v r / (1+r*‖v‖^2))

def Cap (E : Submodule ℂ (AB a b)) (p : ℝ) :=
  ∀ (u : H a) (w : H b), ‖project E (pureVec u w)‖^2 ≤ p * ‖pureVec u w‖^2

theorem cap_of_optimality (y : k → AB a b) (p base er : ℝ)
    (hp : 0 < p) (hy : ∀ j, y j ≠ 0)
    (ho : Orthonormal ℂ (normalizeCol y))
    (trial : Trial y p base er) (opt : base = er) :
    Cap (supp y) p := by
  intro u w
  let v := pureVec u w
  have le : ∀ r : ℝ, 0 < r → tailGain y p v r ≤ ‖v‖^2 * (1+r*‖v‖^2) := by
    intro r hr
    obtain ⟨cost,hc,he⟩ := trial u w r hr
    apply (div_le_iff₀ (by positivity : 0 < 1+r*‖v‖^2)).mp
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
    dsimp only [v]
    linarith only [he,hc,opt]
  have hi : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : density (normalizeCol y) v / p ≤ ‖v‖^2 * (1+0*‖v‖^2) :=
    le_of_tendsto_of_tendsto (tail_limit y p hp hy v)
      (tendsto_const_nhds.mul (tendsto_const_nhds.add (hi.mul tendsto_const_nhds)))
      (eventually_mem_nhdsWithin.mono fun r hr => le r hr)
  rw [← same_span y,parseval_sector _ ho]
  simpa [mul_comm,v] using (div_le_iff₀ hp).mp hlim

theorem rect_row {F G : Matrix a b ℂ} {p : ℝ} (h : Test F G p) (hp : 0 ≤ p) (i : a) :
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
  · exact hz ▸ hp
  · exact le_of_mul_le_mul_right hn hz

attribute [local instance] Matrix.frobeniusSeminormedAddCommGroup
theorem small_cover (E : Submodule ℂ (AB a b)) (u : i → H a) (v : i → H b)
    (cover : E ≤ productSpan u v) {p : ℝ} (hp : 0 < p) (cap : Cap E p)
    (z : AB a b) (hz : z ∈ E) (hn : ‖z‖ = 1) :
    1 ≤ (Fintype.card i : ℝ) * p := by
  classical
  let X : Matrix a b ℂ := vec.symm z
  have he : vec X = z := vec.apply_symm_apply z
  have ex : X ∈ matrices E := mem_matrices.mpr (he.symm ▸ hz)
  have hx : frob X = 1 := by
    have e := vec_norm X
    rw [he,hn] at e
    unfold frob at *
    nlinarith [norm_nonneg X]
  have test : Test 0 X p := by
    intro f g
    let l : H a := (WithLp.equiv 2 _).symm f
    let r : H b := (WithLp.equiv 2 _).symm g
    have h := (proj_lower E ex hx l r).trans (cap l (bar r))
    rw [pure_norm,bar_norm,mul_pow,← mass_eq,← mass_eq,← mul_assoc] at h
    have zero : entry 0 f g = 0 := by simp [entry]
    rw [zero,map_zero,zero_add]
    exact h
  let A : Matrix a i ℂ := fun l j => u j l
  let B : Matrix b i ℂ := fun l j => bar (v j) l
  have cv : Covered (matrices E) A B := span_covered _ _ _ (transfer_span E u v cover)
  obtain ⟨q,L,hl,el,cl⟩ := support_basis A
  obtain ⟨s,R,hr,er,_⟩ := support_basis B
  obtain ⟨l,r⟩ := covered_fix cv el er ex
  have ht := compress_test hl hr test
  calc
    1 = energy (Lᴴ*X*R) := by rw [(compress_eq l r).1,← frob_sq,hx,one_pow]
    _ ≤ ∑ _j : Subtype q, p := sum_le_sum fun j _ => rect_row ht hp.le j
    _ = (Fintype.card (Subtype q) : ℝ) * p := by simp
    _ ≤ _ := by
      rw [cl]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Matrix.rank_le_card_width A)) hp.le

theorem rank_obstruction (E : Submodule ℂ (AB a b)) (u : i → H a) (v : i → H b)
    (cover : E ≤ productSpan u v) {p : ℝ} (hp : 0 < p) (half : p < 1/2)
    (cap : Cap E p) (z : AB a b) (hz : z ∈ E) (hn : ‖z‖ = 1)
    (count : Fintype.card i = 2 * finrank ℂ E) :
    2 ≤ finrank ℂ E ∧ sOne E ≤ p ∧ 3/p-4 < (Fintype.card i : ℝ) := by
  classical
  have hd : 2 ≤ finrank ℂ E := by
    by_contra ht
    have hm : Fintype.card i ≤ 2 := by omega
    have hm' : (Fintype.card i : ℝ) ≤ 2 := by exact_mod_cast hm
    nlinarith [small_cover E u v cover hp cap z hz hn]
  have hs : sOne E ≤ p := by
    obtain ⟨x,⟨l,r,hl,hr,rfl⟩,e⟩ := (maxima E hd).2.1.1
    rw [e,expectation,Complex.ofReal_re]
    simpa [pure_norm,hl,hr] using cap l r
  refine ⟨hd,hs,?_⟩
  have h := projection_sector E hd u v cover
  rw [count,Nat.cast_mul,Nat.cast_ofNat] at h ⊢
  apply sub_lt_iff_lt_add.mpr
  apply (div_lt_iff hp).mpr
  nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) (finrank ℂ E))]

/-- Consequences of saturation. Product bases are provided by product_basis. -/
def StructureAt (x : Bool × k → AB a b) (p : ℝ) :=
  sector x false ≤ (sector x true)ᗮ ∧
  (∀ q, finrank ℂ (sector x q) = Fintype.card k) ∧
  finrank ℂ (supp x) = 2 * Fintype.card k ∧
  2 ≤ finrank ℂ (sector x true) ∧ sOne (sector x true) ≤ p ∧
  3/p-4 < (finrank ℂ (supp x) : ℝ)

theorem equality_sectors [DecidableEq k] [Nonempty k]
    (x : Bool × k → AB a b) (t : k → ℝ) (u : i → H a) (v : i → H b)
    {p base er : ℝ} (hp : 0 < p) (half : p < 1/2) (ht : ∀ l, 0 < t l)
    (ind : Independent x p t)
    (sep : ∀ z, density x z = density (fun j => pureVec (u j) (v j)) z)
    (trial : Trial (fun l => x (true,l)) p base er) (opt : base = er) :
    StructureAt x p := by
  classical
  have h := normalized ind hp half ht
  have ho := sector_orthonormal h true
  let y := fun l => x (true,l)
  have hy : ∀ l, y l ≠ 0 := by
    intro l he
    have e := ho.1 l
    change ‖normalizeCol y l‖ = 1 at e
    simp [normalizeCol,he] at e
  have cap := cap_of_optimality y p base er hp hy ho trial opt
  obtain ⟨s,fs,f,g,e,_,hc⟩ := product_basis x u v sep
  let l := Classical.arbitrary k
  have hz : normalizeCol y l ∈ sector x true :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨l,rfl⟩)
  have cv := sector_le x true
  rw [e] at cv
  have r := rank_obstruction _ f g cv hp half cap _ hz (ho.1 l)
    (by rw [hc,support_size h,sector_size h])
  rw [hc] at r
  exact ⟨sectors_orthogonal ind,sector_size h,support_size h,r⟩

/-- All information quantities use a common unit (nats for Trial).
publishedKeyBound is Horodecki et al., quant-ph/0506189v2, Theorem 9. -/
theorem physical_loss [DecidableEq k] [Nonempty k]
    (x : Bool × k → AB a b) (t : k → ℝ) (u : i → H a) (v : i → H b)
    {p loss key reg er entropy infoQC : ℝ}
    (hp : 0 < p) (half : p < 1/2) (ht : ∀ l, 0 < t l)
    (sep : ∀ z, density x z = density (fun j => pureVec (u j) (v j)) z)
    (rate : loss ≤ key) (publishedKeyBound : key ≤ reg) (oneCopy : reg ≤ er)
    (comparator : er ≤ 2*entropy - infoQC) (nonneg : 0 ≤ infoQC)
    (zeroInfo : infoQC = 0 → Independent x p t)
    (variation : Independent x p t →
      Trial (fun l => x (true,l)) p (2*entropy - infoQC) er) :
    loss ≤ er ∧ er ≤ 2*entropy ∧
      (er = 2*entropy → StructureAt x p) ∧ (loss = 2*entropy → StructureAt x p) := by
  have le := (rate.trans publishedKeyBound).trans oneCopy
  have upper : er ≤ 2*entropy := by linarith
  have sat (e : er = 2*entropy) : StructureAt x p := by
    have ind := zeroInfo (by linarith)
    exact equality_sectors x t u v hp half ht ind sep (variation ind) (by linarith)
  exact ⟨le,upper,sat,fun e => sat (by linarith)⟩

theorem rank_exclusion (x : Bool × k → AB a b) {er ceiling p : ℝ}
    (upper : er ≤ ceiling) (sat : er = ceiling → StructureAt x p)
    (low : (finrank ℂ (supp x) : ℝ) ≤ 3/p-4) : er < ceiling :=
  upper.lt_of_ne fun e => not_lt_of_ge low (sat e).2.2.2.2.2

/-- A common gap for all rates bounded by er. The cost functions may be
indexed by full-rank separable comparators in fixed local dimensions. -/
theorem uniform_gap {X J : Type} [TopologicalSpace X] {K : Set X}
    (compact : IsCompact K) (er : X → ℝ) (cost : J → X → ℝ) (ceiling : ℝ)
    (strict : ∀ x ∈ K, er x < ceiling)
    (continuous : ∀ j, Continuous (cost j))
    (bound : ∀ x ∈ K, ∀ j, er x ≤ cost j x)
    (approx : ∀ x ∈ K, ∀ c : ℝ, er x < c → ∃ j, cost j x < c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, er x ≤ ceiling - ε := by
  classical
  let I := J × {r : ℝ // 0 < r}
  let U := fun i : I => {x | cost i.1 x < ceiling - i.2.val}
  have op : ∀ i, IsOpen (U i) := fun i => isOpen_lt (continuous i.1) continuous_const
  have cover : K ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨j,hj⟩ := approx x hx ceiling (strict x hx)
    refine Set.mem_iUnion.mpr ⟨(j,⟨(ceiling-cost j x)/2,by linarith⟩),?_⟩
    change cost j x < ceiling - (ceiling-cost j x)/2
    linarith
  obtain ⟨s,hs⟩ := compact.elim_finite_subcover U op cover
  have witness (x : X) (hx : x ∈ K) : ∃ i ∈ s, cost i.1 x < ceiling - i.2.val := by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hs hx)
    obtain ⟨his,hxU⟩ := Set.mem_iUnion.mp hi
    exact ⟨i,his,hxU⟩
  by_cases ne : s.Nonempty
  · obtain ⟨i,_,mi⟩ := s.exists_min_image (fun j => j.2.val) ne
    refine ⟨i.2.val,i.2.property,?_⟩
    intro x hx
    obtain ⟨j,hj,h⟩ := witness x hx
    exact (bound x hx j.1).trans (h.le.trans (sub_le_sub_left (mi j hj) ceiling))
  · refine ⟨1,one_pos,?_⟩
    intro x hx
    obtain ⟨j,hj,_⟩ := witness x hx
    exact (ne ⟨j,hj⟩).elim

#print axioms col_norm
#print axioms normalized
#print axioms same_span
#print axioms sector_orthonormal
#print axioms span_size
#print axioms sector_size
#print axioms support_size
#print axioms sector_le
#print axioms orth_span
#print axioms sectors_orthogonal
#print axioms kernel
#print axioms equal_support
#print axioms product_basis
#print axioms parseval_sector
#print axioms tail_limit
#print axioms cap_of_optimality
#print axioms rect_row
#print axioms small_cover
#print axioms rank_obstruction
#print axioms equality_sectors
#print axioms physical_loss
#print axioms rank_exclusion
#print axioms uniform_gap
end Pencil.Physical
