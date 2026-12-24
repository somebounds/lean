import SomeBounds.Decoupling.TableTransfer.ExpansionFormula

-- WeightSections.lean

-- CellRows.lean

/-!
# Average the rows outside the supremum

Averaging the bounds over the rows in M leaves the average of the
original coefficient over just the cell in C. The rows in C are the
first factor, the rows in M the second.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.FiniteCells

variable {Z Y J : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
  [Fintype J] {η : Measure Z} {ρ : Measure Y}
  [IsFiniteMeasure η] [IsFiniteMeasure ρ] {F : Z × Y → ℝ}

structure Cells (Y J : Type*) [MeasurableSpace Y] where
  atIndex : J → Set Y
  measurable : ∀ j, MeasurableSet (atIndex j)
  disjoint : Pairwise (fun j k => Disjoint (atIndex j) (atIndex k))
  cover : (⋃ j, atIndex j) = Set.univ

omit [Fintype J] [IsFiniteMeasure η] in
lemma row_bound (A : Set Z) (B : Set Y) (hf : 0 ≤ᵐ[η.prod ρ] F)
    {b : ℝ} (hb : b ≤ ((η.prod ρ).real (A ×ˢ B))⁻¹ * ∫ r in A ×ˢ B, F r ∂η.prod ρ) :
    ρ.real B * b ≤ (η.real A)⁻¹ * ∫ r in A ×ˢ B, F r ∂η.prod ρ := by
  by_cases hz : ρ.real B = 0
  · rw [hz,zero_mul]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
      (integral_nonneg_of_ae (ae_restrict_of_ae hf))
  rw [measureReal_prod_prod,mul_inv] at hb
  refine (mul_le_mul_of_nonneg_left hb measureReal_nonneg).trans_eq ?_
  rw [← mul_assoc,mul_left_comm (ρ.real B),mul_inv_cancel₀ hz,mul_one]

theorem average_rows (A : Set Z) (ha : MeasurableSet A) (M : Cells Y J)
    (hi : Integrable F (η.prod ρ)) (hf : 0 ≤ᵐ[η.prod ρ] F)
    {b : J → ℝ} (hb : ∀ j, 0 ≤ b j ∧ b j ≤ ((η.prod ρ).real (A ×ˢ M.atIndex j))⁻¹ *
      ∫ r in A ×ˢ M.atIndex j, F r ∂η.prod ρ) :
    0 ≤ ∑ j, ρ.real (M.atIndex j) * b j ∧
      ∑ j, ρ.real (M.atIndex j) * b j ≤ (η.real A)⁻¹ * ∫ z in A, ∫ y, F (z,y) ∂ρ ∂η := by
  refine ⟨sum_nonneg fun j _ => mul_nonneg measureReal_nonneg (hb j).1,?_⟩
  refine (sum_le_sum (s := univ) fun j _ => row_bound A (M.atIndex j) hf (hb j).2).trans_eq ?_
  rw [← Finset.mul_sum]
  congr 1
  have hm (j : J) := ha.prod (M.measurable j)
  have hd : Pairwise (fun j k => Disjoint (A ×ˢ M.atIndex j) (A ×ˢ M.atIndex k)) := by
    intro j k hj
    exact Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp (M.disjoint hj) hx.2 hy.2
  have he : (⋃ j, A ×ˢ M.atIndex j) = A ×ˢ Set.univ := by
    ext r
    simp only [Set.mem_prod,Set.mem_iUnion,exists_and_left]
    rw [← Set.mem_iUnion,M.cover]
  rw [← integral_iUnion_fintype hm hd (fun _ => hi.integrableOn),he,
    setIntegral_prod _ hi.integrableOn]
  simp


end SomeBounds.Decoupling.FiniteCells
end

-- CellPower.lean

/-!
# Take powers after the rows have been averaged

A coefficient bounded by the average on each cell has no larger
p-th moment than the original coefficient. Null cells drop out.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.FiniteCells

variable {Z K : Type*} [MeasurableSpace Z] [Fintype K]
  {η : Measure Z} [IsFiniteMeasure η] {G : Z → ℝ} {p : ℝ}

lemma power_on_cell (A : Set Z) (hp : 1 ≤ p) (hg : 0 ≤ᵐ[η] G)
    (hi : Integrable G η) (hj : Integrable (fun z => G z ^ p) η)
    {b : ℝ} (hb : 0 ≤ b ∧ b ≤ (η.real A)⁻¹ * ∫ z in A, G z ∂η) :
    η.real A * b ^ p ≤ ∫ z in A, G z ^ p ∂η := by
  by_cases hz : η A = 0
  · simp [measureReal_def,hz,Measure.restrict_eq_zero.mpr hz]
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hc : Continuous (fun x : ℝ => x ^ p) := continuous_id.rpow_const (fun _ => Or.inr hp0)
  have hn : ∀ᵐ z ∂η.restrict A, G z ∈ Set.Ici 0 := ae_restrict_of_ae hg
  have ht := (convexOn_rpow hp).map_set_average_le hc.continuousOn isClosed_Ici
    hz (measure_ne_top _ _) hn hi.integrableOn hj.integrableOn
  simp only [setAverage_eq,smul_eq_mul] at ht
  have hm := (measureReal_eq_zero_iff (measure_ne_top η A)).not.mpr hz
  refine (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow hb.1 hb.2 hp0).trans ht)
    measureReal_nonneg).trans_eq ?_
  rw [← mul_assoc,mul_inv_cancel₀ hm,one_mul]

theorem power_cells (C : Cells Z K) (hp : 1 ≤ p) (hg : 0 ≤ᵐ[η] G)
    (hi : Integrable G η) (hj : Integrable (fun z => G z ^ p) η)
    {b : K → ℝ} (hb : ∀ k, 0 ≤ b k ∧ b k ≤ (η.real (C.atIndex k))⁻¹ *
      ∫ z in C.atIndex k, G z ∂η) :
    ∑ k, η.real (C.atIndex k) * b k ^ p ≤ ∫ z, G z ^ p ∂η := by
  refine (sum_le_sum (s := univ) fun k _ =>
    power_on_cell (C.atIndex k) hp hg hi hj (hb k)).trans_eq ?_
  rw [← integral_iUnion_fintype C.measurable C.disjoint (fun _ => hj.integrableOn),
    C.cover,setIntegral_univ]


end SomeBounds.Decoupling.FiniteCells
end

-- CellBound.lean

/-!
# Mixed coefficients decrease under averaging

For the fixed label indices, suppose an integrable function F bounds
the norm of the original pairing for each lifted test. Compare the
finite supremum with F, then average out the middle rows, and finally
take the p-th moment over the remaining rows.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.FiniteCells

variable {D S C E : Type*} [Fintype D] [Fintype C] [MeasurableSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : D → Measure S} [∀ j, IsProbabilityMeasure (P j)]
  {q : D → S → C} {h : (D → S) → E}

variable {I T Z Y J K : Type*} [Fintype I] [Nonempty T] [Fintype J] [Fintype K]
  [MeasurableSpace Z] [MeasurableSpace Y] {η : Measure Z} {ρ : Measure Y}
  [IsFiniteMeasure η] [IsFiniteMeasure ρ]
  {ν : I → D → Measure S} [∀ i j, IsProbabilityMeasure (ν i j)]
  {u : I → D → S → C} {g : I → (Z × Y) × (D → S) → E}
  {a : T → I → (D → C) → ℝ} {F : Z × Y → ℝ} {p : ℝ}

theorem mixed_power (R : Cells Z K) (M : Cells Y J) (hp : 1 ≤ p)
    (hu : ∀ i, partitioned (u i))
    (hi : ∀ i, Integrable (g i) ((η.prod ρ).prod (Measure.pi (ν i))))
    (hf : Integrable F (η.prod ρ)) (hb : Dominates (η.prod ρ) ν u g a F)
    (hj : Integrable (fun z => (∫ y, F (z,y) ∂ρ) ^ p) η) :
    (∑ k, η.real (R.atIndex k) * (∑ j, ρ.real (M.atIndex j) *
      best (η.prod ρ) (R.atIndex k ×ˢ M.atIndex j) ν u g a) ^ p) ≤
      ∫ z, (∫ y, F (z,y) ∂ρ) ^ p ∂η := by
  have hn : 0 ≤ᵐ[η.prod ρ] F := by
    obtain ⟨t⟩ := ‹Nonempty T›
    filter_upwards [hb t] with r hr
    exact (norm_nonneg _).trans hr
  have hg : 0 ≤ᵐ[η] (fun z => ∫ y, F (z,y) ∂ρ) := by
    filter_upwards [Measure.ae_ae_of_ae_prod (p := fun r => 0 ≤ F r) hn] with z hz
    exact integral_nonneg_of_ae hz
  refine power_cells R hp hg hf.integral_prod_left hj fun k => ?_
  exact average_rows (R.atIndex k) (R.measurable k) M hf hn
    (fun j => envelope (R.atIndex k ×ˢ M.atIndex j) hu hi hf hb)


end SomeBounds.Decoupling.FiniteCells
end

-- CellProduct.lean

/-!
# Lift products of admissible tests

One family of tests is used for the labels of each tested slot.
Reading those values at the original observations preserves each
sum of squared norms. Repeated occurrences use that same test.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.FiniteCells

variable {D S C E : Type*} [Fintype D] [Fintype C] [MeasurableSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : D → Measure S} [∀ j, IsProbabilityMeasure (P j)]
  {q : D → S → C} {h : (D → S) → E}

variable {L I T Ω : Type*} [Fintype L] [Fintype I] [MeasurableSpace Ω]
  {ν : D → L → Measure S} [∀ j i, IsProbabilityMeasure (ν j i)]
  {u : D → L → S → C}

lemma slot_square (Q : Measure S) [IsProbabilityMeasure Q] {w : S → C}
    (hw : ∀ c, MeasurableSet (w ⁻¹' {c})) (v : C → ℝ) :
    Measurable (v ∘ w) ∧ Integrable (fun x => v (w x) ^ 2) Q ∧
      (∫ x, v (w x) ^ 2 ∂Q) = ∑ c, Q.real (w ⁻¹' {c}) * v c ^ 2 := by
  have he (b : C → ℝ) : (fun x => b (w x)) =
      fun x => ∑ c, (w ⁻¹' {c}).indicator (fun _ => b c) x := by
    funext x
    rw [sum_eq_single (w x)]
    · simp
    · intro c _ hc
      exact Set.indicator_of_notMem (show x ∉ w ⁻¹' {c} from fun hx => hc (Eq.symm hx)) _
    · simp
  constructor
  · change Measurable (fun x => v (w x))
    rw [he v]
    exact Finset.measurable_fun_sum _ fun c _ => measurable_const.indicator (hw c)
  have hi (c) := (integrable_const (μ := Q) (v c ^ 2)).indicator (hw c)
  have he2 := he (fun c => v c ^ 2)
  rw [he2]
  refine ⟨integrable_finsetSum _ fun c _ => hi c,?_⟩
  rw [integral_finsetSum _ (fun c _ => hi c)]
  exact sum_congr rfl fun c _ => by rw [integral_indicator (hw c),setIntegral_const,smul_eq_mul]

def admissible (ν : D → L → Measure S) (f : D → L → S → ℝ) :=
  (∀ j i, Measurable (f j i)) ∧
  (∀ j i, Integrable (fun x => (f j i x)^2) (ν j i)) ∧
  ∀ j, (∑ i, ∫ x, (f j i x)^2 ∂ν j i) ≤ 1

omit [Fintype D] in
lemma lift_admissible (hu : ∀ j i c, MeasurableSet (u j i ⁻¹' {c}))
    (v : D → L → C → ℝ)
    (hv : ∀ j, (∑ i, ∑ c, (ν j i).real (u j i ⁻¹' {c}) * v j i c ^ 2) ≤ 1) :
    admissible ν (fun j i => v j i ∘ u j i) := by
  have he (j i) := slot_square (ν j i) (hu j i) (v j i)
  refine ⟨fun j i => (he j i).1,fun j i => (he j i).2.1,fun j => ?_⟩
  exact (sum_congr rfl fun i _ => (he j i).2.2).trans_le (hv j)

set_option maxHeartbeats 640000 in
theorem product_envelope {μ : Measure Ω} {g : I → Ω × (D → S) → E} {F : Ω → ℝ}
    (ix : I → D → L) (hu : ∀ j i c, MeasurableSet (u j i ⁻¹' {c}))
    (v : T → D → L → C → ℝ)
    (hv : ∀ t j, (∑ i, ∑ c, (ν j i).real (u j i ⁻¹' {c}) * v t j i c ^ 2) ≤ 1)
    (hf : ∀ f, admissible ν f → ∀ᵐ r ∂μ,
      ‖∑ i, ∫ x, (∏ j, f j (ix i j) (x j)) • g i (r,x) ∂Measure.pi
        (fun j => ν j (ix i j))‖ ≤ F r) :
    Dominates μ (fun i j => ν j (ix i j)) (fun i j => u j (ix i j)) g
      (fun t i z => ∏ j, v t j (ix i j) (z j)) F :=
  by
    intro t
    have ht := hf (fun j i => v t j i ∘ u j i) (lift_admissible hu (v t) (hv t))
    simpa only [Function.comp_apply,score,code] using ht


end SomeBounds.Decoupling.FiniteCells
end

-- SectionMoment.lean

/-!
# A ring of sets with countably many sections

Code only the parameter r. Taking a pair of codes makes a common
refinement. The resulting ring contains all measurable cylinders
and therefore generates the product sigma field.
-/

open Finset MeasureTheory Filter
open scoped Classical ENNReal Topology
noncomputable section
namespace SomeBounds.Decoupling.SectionBounds

variable {R X : Type*} [MeasurableSpace R] [MeasurableSpace X]

def Decides {A : Type*} (g : R × X → A) :=
  ∃ q : R → ℕ, Measurable q ∧ ∀ r s, q r = q s → ∀ x, g (r,x) = g (s,x)

omit [MeasurableSpace X] in
lemma join {A B C : Type*} {g : R × X → A} {h : R × X → B}
    (hg : Decides g) (hh : Decides h) (f : A → B → C) :
    Decides (fun z => f (g z) (h z)) := by
  obtain ⟨q,hq,hg⟩ := hg
  obtain ⟨k,hk,hh⟩ := hh
  have hm : Measurable (fun z : ℕ × ℕ => Nat.pair z.1 z.2) := measurable_of_countable _
  refine ⟨fun r => Nat.pair (q r) (k r),hm.comp (hq.prodMk hk),?_⟩
  intro r s h x
  obtain ⟨h1,h2⟩ := Nat.pair_eq_pair.mp h
  exact congrArg₂ f (hg r s h1 x) (hh r s h2 x)

def events (R X : Type*) [MeasurableSpace R] [MeasurableSpace X] : Set (Set (R × X)) :=
  {s | MeasurableSet s ∧ Decides (fun z => z ∈ s)}

lemma events_ring (R X : Type*) [MeasurableSpace R] [MeasurableSpace X] :
    IsSetRing (events R X) := by
  constructor
  · exact ⟨MeasurableSet.empty,fun _ => 0,measurable_const,fun _ _ _ _ => rfl⟩
  · rintro s t ⟨hs,ha⟩ ⟨ht,hb⟩
    exact ⟨hs.union ht,join ha hb Or⟩
  · rintro s t ⟨hs,ha⟩ ⟨ht,hb⟩
    exact ⟨hs.diff ht,join ha hb (fun a b => a ∧ ¬b)⟩

lemma generates (R X : Type*) [MeasurableSpace R] [MeasurableSpace X] :
    (inferInstance : MeasurableSpace (R × X)) = MeasurableSpace.generateFrom (events R X) := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rintro _ ⟨s,hs,rfl⟩
      apply MeasurableSpace.measurableSet_generateFrom
      refine ⟨measurable_fst hs,s.indicator (fun _ => 1),measurable_const.indicator hs,?_⟩
      intro r t h x
      change (r ∈ s) = (t ∈ s)
      apply propext
      by_cases hr : r ∈ s <;> by_cases ht : t ∈ s <;> simp_all [Set.indicator]
    · rintro _ ⟨s,hs,rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨measurable_snd hs,fun _ => 0,measurable_const,fun _ _ _ _ => rfl⟩
  exact MeasurableSpace.generateFrom_le fun _ h => h.1

open scoped symmDiff

lemma event_close {M : Measure (R × X)} [IsFiniteMeasure M] {s : Set (R × X)}
    (hs : MeasurableSet s) {δ : ℝ≥0∞} (hd : 0 < δ) :
    ∃ t ∈ events R X, M (t ∆ s) < δ := by
  have hc : ∃ U : Set (Set (R × X)), U.Countable ∧ U ⊆ events R X ∧ M (⋃₀ U)ᶜ = 0 :=
    ⟨{Set.univ},Set.countable_singleton _,Set.singleton_subset_iff.mpr
      ⟨MeasurableSet.univ,fun _ => 0,measurable_const,fun _ _ _ _ => rfl⟩,by simp⟩
  exact exists_measure_symmDiff_lt_of_generateFrom_isSetRing (events_ring R X) hc
    (generates R X) hs hd

end SomeBounds.Decoupling.SectionBounds
end

/-!
# Approximate by functions with countably many sections

The approximation works for each finite exponent. Only the family
of sections of the approximant has to be countable.
-/

open Finset MeasureTheory Filter
open scoped Classical ENNReal Topology
noncomputable section
namespace SomeBounds.Decoupling.SectionBounds

variable {R X : Type*} [MeasurableSpace R] [MeasurableSpace X]
variable {E : Type*} [NormedAddCommGroup E]
variable {M : Measure (R × X)} [IsFiniteMeasure M] {p : ℝ≥0∞}
open scoped symmDiff

def step (M : Measure (R × X)) (p : ℝ≥0∞) (g : R × X → E) :=
  MemLp g p M ∧ Decides g

lemma indicator_close (hp : p ≠ 0) (hu : p ≠ ∞) (c : E) {s : Set (R × X)}
    (hs : MeasurableSet s) {ε : ℝ≥0∞} (he : ε ≠ 0) :
    ∃ g : R × X → E, eLpNorm (g - s.indicator fun _ => c) p M ≤ ε ∧ step M p g := by
  let a := ‖c‖ₑ + 1
  have ha : a ≠ 0 := by unfold a; positivity
  have ht : a ≠ ∞ := by unfold a; finiteness
  have hr := ENNReal.toReal_pos hp hu
  have hd := ENNReal.rpow_pos_of_nonneg (ENNReal.div_pos he ht) hr.le
  obtain ⟨t,⟨hm,q,hq,hc⟩,hh⟩ := event_close (M := M) hs hd
  refine ⟨t.indicator (fun _ => c),?_,(memLp_const _).indicator hm.nullMeasurableSet,q,hq,?_⟩
  · rw [eLpNorm_indicator_sub_indicator _ hm.nullMeasurableSet hs.nullMeasurableSet,
      eLpNorm_indicator_const (hm.symmDiff hs).nullMeasurableSet hp hu,one_div]
    have hb := ENNReal.rpow_le_rpow hh.le (inv_pos.mpr hr).le
    rw [ENNReal.rpow_rpow_inv hr.ne'] at hb
    refine (mul_le_mul_right hb _).trans ?_
    exact (mul_le_mul_left (show ‖c‖ₑ ≤ a from le_add_of_nonneg_right bot_le) _).trans_eq
      (ENNReal.mul_div_cancel ha ht)
  intro r u h x
  have hx : (r,x) ∈ t ↔ (u,x) ∈ t := Eq.to_iff (hc r u h x)
  simp only [Set.indicator,hx]

theorem dense_sections {g : R × X → E} (hg : MemLp g p M) (hp : p ≠ 0) (hu : p ≠ ∞)
    {ε : ℝ≥0∞} (he : ε ≠ 0) :
    ∃ f : R × X → E, eLpNorm (g - f) p M ≤ ε ∧ step M p f :=
  MemLp.induction_dense hu (step M p)
    (fun c _ hs _ _ hε => indicator_close hp hu c hs hε)
    (fun _ _ h1 h2 => ⟨h1.1.add h2.1,join h1.2 h2.2 (· + ·)⟩) hg he

end SomeBounds.Decoupling.SectionBounds
end

/-!
# Norms of the sections

Take the norm first over the tested observations x. Its p-th power
is the section integral of the p-th power. Integrating once more
recovers the norm under the joint product law.
-/

open Finset MeasureTheory Filter
open scoped Classical ENNReal Topology
noncomputable section
namespace SomeBounds.Decoupling.SectionBounds

variable {R X : Type*} [MeasurableSpace R] [MeasurableSpace X]
variable {E : Type*} [NormedAddCommGroup E]
variable {Q : Measure X} {μ : Measure R} {p : ℝ≥0∞}
  {g : R × X → E} {h : X → E}

def size (Q : Measure X) (p : ℝ≥0∞) (h : X → E) :=
  (∫ x, ‖h x‖ ^ p.toReal ∂Q) ^ p.toReal⁻¹

lemma size_nn (Q : Measure X) (p : ℝ≥0∞) (h : X → E) : 0 ≤ size Q p h :=
  Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg (h x)) _) _

lemma size_eq (hp : p ≠ 0) (hu : p ≠ ∞) (hh : MemLp h p Q) :
    ENNReal.ofReal (size Q p h) = eLpNorm h p Q :=
  (MemLp.eLpNorm_eq_integral_rpow_norm hp hu hh).symm

lemma size_pow (hp : p ≠ 0) (hu : p ≠ ∞) (Q : Measure X) (h : X → E) :
    ‖size Q p h‖ ^ p.toReal = ∫ x, ‖h x‖ ^ p.toReal ∂Q := by
  rw [Real.norm_of_nonneg (size_nn _ _ _),size]
  exact Real.rpow_inv_rpow (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg (h x)) _)
    (ENNReal.toReal_pos hp hu).ne'

def radius (Q : Measure X) (p : ℝ≥0∞) (g : R × X → E) (r : R) :=
  size Q p (fun x => g (r,x))

variable [IsProbabilityMeasure Q]

lemma sections_lp [IsFiniteMeasure μ] (hp : p ≠ 0) (hu : p ≠ ∞) (hg : MemLp g p (μ.prod Q)) :
    ∀ᵐ r ∂μ, MemLp (fun x => g (r,x)) p Q := by
  filter_upwards [hg.aestronglyMeasurable.prodMk_left,
    (hg.integrable_norm_rpow hp hu).prod_right_ae] with r hm hi
  exact (integrable_norm_rpow_iff hm hp hu).mp hi

lemma radius_lp (hp : p ≠ 0) (hu : p ≠ ∞) (hg : MemLp g p (μ.prod Q)) :
    MemLp (radius Q p g) p μ := by
  have hi := (hg.integrable_norm_rpow hp hu).integral_prod_left
  have hm : AEStronglyMeasurable (radius Q p g) μ :=
    (hi.aemeasurable.pow_const p.toReal⁻¹).aestronglyMeasurable
  refine (integrable_norm_rpow_iff hm hp hu).mp ?_
  simp only [radius,size_pow hp hu]
  exact hi

theorem radius_norm [IsFiniteMeasure μ] (hp : p ≠ 0) (hu : p ≠ ∞)
    (hg : MemLp g p (μ.prod Q)) : eLpNorm (radius Q p g) p μ = eLpNorm g p (μ.prod Q) := by
  rw [← size_eq hp hu (radius_lp hp hu hg),← size_eq hp hu hg]
  unfold size
  simp only [radius,size_pow hp hu]
  rw [integral_prod _ (hg.integrable_norm_rpow hp hu)]

end SomeBounds.Decoupling.SectionBounds
end

/-!
# Convergence of the sections for almost every parameter

Fubini identifies the L² norm of the section errors with the original
error. Take a subsequence in the parameter space only. This gives
one null set for all the tests on each section.
-/

open Finset MeasureTheory Filter
open scoped Classical ENNReal Topology
noncomputable section
namespace SomeBounds.Decoupling.SectionBounds

variable {R X : Type*} [MeasurableSpace R] [MeasurableSpace X]
variable {E : Type*} [NormedAddCommGroup E]
variable {μ : Measure R} [IsFiniteMeasure μ] {Q : Measure X} [IsProbabilityMeasure Q]
  {g : R × X → E}

lemma positive_sequence :
    ∃ δ : ℕ → ℝ≥0∞, (∀ n, δ n ≠ 0) ∧ Tendsto δ atTop (𝓝 0) := by
  refine ⟨fun n => ENNReal.ofReal (1 / ((n:ℝ) + 1)),fun _ => by positivity,?_⟩
  simpa only [ENNReal.ofReal_zero, Function.comp_def] using
    (ENNReal.continuous_ofReal.tendsto _).comp tendsto_one_div_add_atTop_nhds_zero_nat

theorem section_approx (hg : MemLp g 2 (μ.prod Q)) :
    ∃ f : ℕ → R × X → E, (∀ n, Decides (f n)) ∧
      ∀ᵐ r ∂μ, (∀ n, MemLp (fun x => f n (r,x)) 2 Q) ∧
        Tendsto (fun n => radius Q 2 (g - f n) r) atTop (𝓝 0) := by
  have hp : (2:ℝ≥0∞) ≠ 0 := by norm_num
  have hu : (2:ℝ≥0∞) ≠ ∞ := by norm_num
  obtain ⟨δ,hn,ht⟩ := positive_sequence
  choose f hf hm using fun n => dense_sections hg hp hu (hn n)
  have he : Tendsto (fun n => eLpNorm (radius Q 2 (g - f n) - 0) 2 μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) ?_
    intro n
    dsimp only
    rw [sub_zero,radius_norm hp hu (hg.sub (hm n).1)]
    exact hf n
  have hc : TendstoInMeasure μ (fun n => radius Q 2 (g - f n)) atTop 0 :=
    tendstoInMeasure_of_tendsto_eLpNorm hp he
  obtain ⟨k,_,hk⟩ := hc.exists_seq_tendsto_ae
  refine ⟨fun n => f (k n),fun n => (hm (k n)).2,?_⟩
  exact (ae_all_iff.mpr (fun n => sections_lp hp hu (hm (k n)).1)).and hk

end SomeBounds.Decoupling.SectionBounds
end

/-!
# The same error bound for every test

A scalar test with second moment at most one defines a contraction
from the vector-valued L² space to the target Banach space. This
estimate applies simultaneously to all tests.
-/

open Finset MeasureTheory Filter
open scoped Classical ENNReal Topology
noncomputable section
namespace SomeBounds.Decoupling.SectionBounds

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : Measure X} {a : X → ℝ} {g h : X → E} {p : ℝ≥0∞}

def UnitTest (Q : Measure X) (a : X → ℝ) := MemLp a 2 Q ∧ eLpNorm a 2 Q ≤ 1

lemma test_int (ha : UnitTest Q a) (hg : MemLp g 2 Q) :
    Integrable (fun x => a x • g x) Q :=
  memLp_one_iff_integrable.mp (ha.1.smul (r := 1) hg)

lemma test_le (ha : UnitTest Q a) (hg : MemLp g 2 Q) :
    ‖∫ x, a x • g x ∂Q‖ ≤ size Q 2 g := by
  rw [← ENNReal.ofReal_le_ofReal_iff (size_nn Q 2 g),ofReal_norm,
    size_eq (by norm_num) (by norm_num) hg]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have ht : eLpNorm (a • g) 1 Q ≤ eLpNorm a 2 Q * eLpNorm g 2 Q :=
    eLpNorm_smul_le_mul_eLpNorm ha.1.aestronglyMeasurable hg.aestronglyMeasurable
  exact (lintegral_eNorm_le_eLpNorm_one.trans ht).trans (mul_le_of_le_one_left bot_le ha.2)

lemma test_diff (ha : UnitTest Q a) (hg : MemLp g 2 Q) (hh : MemLp h 2 Q) :
    ‖(∫ x, a x • g x ∂Q) - (∫ x, a x • h x ∂Q)‖ ≤ size Q 2 (g-h) := by
  rw [← integral_sub (test_int ha hg) (test_int ha hh)]
  simpa only [Pi.sub_apply,smul_sub] using test_le ha (hg.sub hh)

omit [NormedSpace ℝ E] in
lemma size_mono [IsProbabilityMeasure Q] (hp : 2 ≤ p) (hu : p ≠ ∞) (hg : MemLp g p Q) :
    size Q 2 g ≤ size Q p g := by
  rw [← ENNReal.ofReal_le_ofReal_iff (size_nn Q p g),
    size_eq (by norm_num) (by norm_num) (hg.mono_exponent hp),
    size_eq (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞) < 2) hp)) hu hg]
  exact eLpNorm_le_eLpNorm_of_exponent_le hp

end SomeBounds.Decoupling.SectionBounds
end

/-!
# A supremum over any nonempty family of simultaneous tests

Each summand uses its own law. For two arrays of sections the
difference between the suprema is bounded by the sum of the L²
errors. No topology or sigma field on the tests is needed.
-/

open Finset MeasureTheory Filter
open scoped Classical ENNReal Topology
noncomputable section
namespace SomeBounds.Decoupling.SectionBounds

variable {X E I T : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [Fintype I] [Nonempty T] {Q : I → Measure X}
  {a : T → I → X → ℝ} {f g : I → X → E}

def value (Q : I → Measure X) (a : T → I → X → ℝ) (g : I → X → E) (t : T) :=
  ∑ i, ∫ x, a t i x • g i x ∂Q i

def peak (Q : I → Measure X) (a : T → I → X → ℝ) (g : I → X → E) :=
  ⨆ t, ‖value Q a g t‖

omit [Nonempty T] in
lemma value_le (ha : ∀ t i, UnitTest (Q i) (a t i)) (hg : ∀ i, MemLp (g i) 2 (Q i)) (t : T) :
    ‖value Q a g t‖ ≤ ∑ i, size (Q i) 2 (g i) :=
  (norm_sum_le _ _).trans (sum_le_sum fun i _ => test_le (ha t i) (hg i))

omit [Nonempty T] in
lemma value_peak (ha : ∀ t i, UnitTest (Q i) (a t i)) (hg : ∀ i, MemLp (g i) 2 (Q i)) (t : T) :
    ‖value Q a g t‖ ≤ peak Q a g := by
  have hb : BddAbove (Set.range fun s => ‖value Q a g s‖) := by
    refine ⟨∑ i, size (Q i) 2 (g i),?_⟩
    rintro _ ⟨s,rfl⟩
    exact value_le ha hg s
  exact le_ciSup hb t

lemma peak_le (ha : ∀ t i, UnitTest (Q i) (a t i)) (hg : ∀ i, MemLp (g i) 2 (Q i)) :
    0 ≤ peak Q a g ∧ peak Q a g ≤ ∑ i, size (Q i) 2 (g i) := by
  obtain ⟨t⟩ := ‹Nonempty T›
  exact ⟨(norm_nonneg _).trans (value_peak ha hg t),ciSup_le (value_le ha hg)⟩

omit [Nonempty T] in
lemma value_diff (ha : ∀ t i, UnitTest (Q i) (a t i))
    (hg : ∀ i, MemLp (g i) 2 (Q i)) (hf : ∀ i, MemLp (f i) 2 (Q i)) (t : T) :
    |‖value Q a g t‖ - ‖value Q a f t‖| ≤ ∑ i, size (Q i) 2 (g i - f i) := by
  refine (abs_norm_sub_norm_le _ _).trans ?_
  unfold value
  rw [← sum_sub_distrib]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => test_diff (ha t i) (hg i) (hf i))

theorem peak_diff (ha : ∀ t i, UnitTest (Q i) (a t i))
    (hg : ∀ i, MemLp (g i) 2 (Q i)) (hf : ∀ i, MemLp (f i) 2 (Q i)) :
    |peak Q a f - peak Q a g| ≤ ∑ i, size (Q i) 2 (g i - f i) := by
  let e := ∑ i, size (Q i) 2 (g i - f i)
  have h1 : peak Q a f ≤ peak Q a g + e := by
    refine ciSup_le fun t => ?_
    have hd := (abs_le.mp (value_diff ha hg hf t)).1
    have hm := value_peak ha hg t
    unfold e
    linarith
  have h2 : peak Q a g ≤ peak Q a f + e := by
    refine ciSup_le fun t => ?_
    have hd := (abs_le.mp (value_diff ha hg hf t)).2
    have hm := value_peak ha hf t
    unfold e
    linarith
  change _ ≤ e
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end SomeBounds.Decoupling.SectionBounds
end

/-!
# Measurability of the actual supremum over tests

For each approximating kernel the parameter is coded by a natural
number. The vector of these codes takes only countably many values,
so applying any function to it is measurable. Pass to the original
supremum on the common set where the section errors tend to zero.
-/

open Finset MeasureTheory Filter
open scoped Classical ENNReal Topology
noncomputable section
namespace SomeBounds.Decoupling.SectionBounds

variable {R X E I T : Type*} [MeasurableSpace R] [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [Nonempty T]
  {μ : Measure R} [IsFiniteMeasure μ] {Q : I → Measure X} [∀ i, IsProbabilityMeasure (Q i)]
  {a : T → I → X → ℝ} {g : I → R × X → E}

def envelope (Q : I → Measure X) (a : T → I → X → ℝ) (g : I → R × X → E) (r : R) :=
  peak Q a (fun i x => g i (r,x))

omit [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma measurable_codes (hg : ∀ i, Decides (g i)) (F : (I → X → E) → ℝ) :
    Measurable (fun r => F (fun i x => g i (r,x))) := by
  choose q hq hc using hg
  let b : R → I → ℕ := fun r i => q i r
  have hb : Measurable b := Measurable.of_eval hq
  let v := fun r => F (fun i x => g i (r,x))
  have ht : Function.FactorsThrough v b := by
    intro r s h
    exact congrArg F (by funext i x; exact hc i r s (congrFun h i) x)
  have hm : Measurable (Function.extend b v (fun _ => 0)) := measurable_of_countable _
  change Measurable v
  rw [← ht.extend_comp (fun _ => 0)]
  exact hm.comp hb

omit [NormedSpace ℝ E] in
lemma good_sections (hg : ∀ i, MemLp (g i) 2 (μ.prod (Q i))) :
    ∀ᵐ r ∂μ, ∀ i, MemLp (fun x => g i (r,x)) 2 (Q i) :=
  ae_all_iff.mpr fun i => sections_lp (by norm_num) (by norm_num) (hg i)

theorem envelope_meas (ha : ∀ t i, UnitTest (Q i) (a t i))
    (hg : ∀ i, MemLp (g i) 2 (μ.prod (Q i))) : AEStronglyMeasurable (envelope Q a g) μ := by
  choose h hc ht using fun i => section_approx (hg i)
  let f (n : ℕ) := envelope Q a (fun i => h i n)
  have hm (n) : Measurable (f n) :=
    measurable_codes (fun i => hc i n) (peak Q a)
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hm n).aestronglyMeasurable) ?_
  filter_upwards [good_sections hg,ae_all_iff.mpr ht] with r hr htr
  have hz : Tendsto (fun n => ∑ i, radius (Q i) 2 (g i - h i n) r) atTop (𝓝 0) := by
    simpa only [sum_const_zero] using (tendsto_finsetSum univ fun i _ => (htr i).2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
    (fun n => norm_nonneg _) ?_
  intro n
  dsimp only
  rw [Real.norm_eq_abs]
  exact peak_diff ha hr (fun i => (htr i).1 n)

end SomeBounds.Decoupling.SectionBounds
end

/-!
# Finite p-th moment of the supremum and of its average

For p at least two the p-norm dominates the second norm in each
tested section. The sum of the section p-norms has finite p-th
moment by Fubini. Taking a further mean preserves this property.
-/

open Finset MeasureTheory Filter
open scoped Classical ENNReal Topology
noncomputable section
namespace SomeBounds.Decoupling.SectionBounds

variable {R X E I T : Type*} [MeasurableSpace R] [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [Nonempty T]
  {μ : Measure R} [IsFiniteMeasure μ] {Q : I → Measure X} [∀ i, IsProbabilityMeasure (Q i)]
  {a : T → I → X → ℝ} {g : I → R × X → E}
variable {p : ℝ≥0∞}

omit [Nonempty T] in
lemma dominates_value (ha : ∀ t i, UnitTest (Q i) (a t i))
    (hg : ∀ i, MemLp (g i) 2 (μ.prod (Q i))) :
    ∀ᵐ r ∂μ, ∀ t, ‖value Q a (fun i x => g i (r,x)) t‖ ≤ envelope Q a g r := by
  filter_upwards [good_sections hg] with r hr
  exact value_peak ha hr

theorem envelope_lp (hp : 2 ≤ p) (hu : p ≠ ∞)
    (ha : ∀ t i, UnitTest (Q i) (a t i)) (hg : ∀ i, MemLp (g i) p (μ.prod (Q i))) :
    MemLp (envelope Q a g) p μ := by
  have hp0 := (lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞) < 2) hp).ne'
  have hg2 := fun i => (hg i).mono_exponent hp
  have hh : MemLp (fun r => ∑ i, radius (Q i) p (g i) r) p μ :=
    memLp_finsetSum univ fun i _ => radius_lp hp0 hu (hg i)
  refine hh.of_le (envelope_meas ha hg2) ?_
  filter_upwards [good_sections hg2,ae_all_iff.mpr (fun i => sections_lp hp0 hu (hg i))] with r hr hs
  obtain ⟨hn,hb⟩ := peak_le ha hr
  change ‖peak Q a (fun i x => g i (r,x))‖ ≤ ‖∑ i, radius (Q i) p (g i) r‖
  rw [Real.norm_of_nonneg hn]
  exact (hb.trans (sum_le_sum fun i _ => size_mono hp hu (hs i))).trans (le_abs_self _)

variable {P : Measure X} [IsProbabilityMeasure P] {h : R × X → ℝ}

lemma mean_lp (hp : 1 ≤ p) (hu : p ≠ ∞) (hi : MemLp h p (μ.prod P)) :
    MemLp (fun r => ∫ x, h (r,x) ∂P) p μ := by
  have hp0 := (zero_lt_one.trans_le hp).ne'
  refine (radius_lp hp0 hu hi).of_le (hi.integrable hp).integral_prod_left.aestronglyMeasurable ?_
  filter_upwards [sections_lp hp0 hu hi] with r hr
  change ‖∫ x, h (r,x) ∂P‖ ≤ ‖size P p (fun x => h (r,x))‖
  rw [Real.norm_of_nonneg (size_nn _ _ _),← ENNReal.ofReal_le_ofReal_iff (size_nn _ _ _),
    size_eq hp0 hu hr,ofReal_norm]
  exact (eNorm_integral_le_lintegral_eNorm _).trans
    (lintegral_eNorm_le_eLpNorm_one.trans (eLpNorm_le_eLpNorm_of_exponent_le hp))

end SomeBounds.Decoupling.SectionBounds
end

-- SectionProducts.lean

/-!
# The tests on the original sections

Each slot carries a family with a bound on the sum of squared norms.
Under the tested product law every product of the selected functions
has second moment at most one, even if some labels recur.
-/

open Finset MeasureTheory Filter
open scoped Classical ENNReal Topology
noncomputable section
namespace SomeBounds.Decoupling.SectionBounds

open FiniteCells
variable {D L S : Type*} [Fintype D] [Fintype L] [MeasurableSpace S]
  {ν : D → L → Measure S} [∀ j i, IsProbabilityMeasure (ν j i)]

lemma square_unit {Q : Measure S} {v : S → ℝ}
    (hm : Measurable v) (hi : Integrable (fun x => v x ^ 2) Q)
    (hb : (∫ x, v x ^ 2 ∂Q) ≤ 1) : UnitTest Q v := by
  have hn : (2:ℝ≥0∞) ≠ 0 := by norm_num
  have ht : (2:ℝ≥0∞) ≠ ∞ := by norm_num
  have hv : MemLp v 2 Q := by
    refine (integrable_norm_rpow_iff hm.aestronglyMeasurable hn ht).mp ?_
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using hi
  refine ⟨hv,?_⟩
  rw [← size_eq hn ht hv,← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold size
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs]
  exact Real.rpow_le_one (integral_nonneg fun _ => sq_nonneg _) hb (by positivity)

def factors (f : D → L → S → ℝ) (l : D → L) (x : D → S) :=
  ∏ j, f j (l j) (x j)

theorem product_unit {f : D → L → S → ℝ} (hf : admissible ν f) (l : D → L) :
    UnitTest (Measure.pi (fun j => ν j (l j))) (factors f l) := by
  have he : (fun x => factors f l x ^ 2) =
      fun x => ∏ j, f j (l j) (x j) ^ 2 := by
    funext x
    rw [factors,Finset.prod_pow]
  refine square_unit (Finset.measurable_fun_prod _ fun j _ =>
    (hf.1 j (l j)).comp (measurable_pi_apply j)) ?_ ?_
  · rw [he]
    exact Integrable.fintype_prod (f := fun j x => f j (l j) x ^ 2) (fun j => hf.2.1 j (l j))
  rw [he,integral_fintype_prod_eq_prod (fun j x => f j (l j) x ^ 2)]
  have hn (j : D) (i : L) : 0 ≤ ∫ x, f j i x ^ 2 ∂ν j i :=
    integral_nonneg fun _ => sq_nonneg _
  have hb (s : Finset D) : (∏ j ∈ s, ∫ x, f j (l j) x ^ 2 ∂ν j (l j)) ≤ 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [prod_insert hj]
      exact (mul_le_of_le_one_right (hn j (l j)) ih).trans
        ((single_le_sum (fun i _ => hn j i) (mem_univ (l j))).trans (hf.2.2 j))
  exact hb univ

abbrev Tests (ν : D → L → Measure S) := {f : D → L → S → ℝ // admissible ν f}

instance tests_exist (ν : D → L → Measure S) : Nonempty (Tests ν) := by
  refine ⟨⟨fun _ _ _ => 0,fun _ _ => measurable_const,?_,?_⟩⟩
  · intro j i
    simp
  intro j
  simp

end SomeBounds.Decoupling.SectionBounds
end

-- SectionActual.lean

/-!
# The actual supremum with one family of functions per slot

Sum over the tuples indexed by i. The label selected in tested slot
j is ix i j. Whenever this label is used, take the same function
from the admissible family.
-/

open Finset MeasureTheory Filter
open scoped Classical ENNReal Topology
noncomputable section
namespace SomeBounds.Decoupling.SectionBounds

open FiniteCells
variable {D L S : Type*} [Fintype D] [Fintype L] [MeasurableSpace S]
  {ν : D → L → Measure S} [∀ j i, IsProbabilityMeasure (ν j i)]

variable {R I E : Type*} [MeasurableSpace R] [Fintype I] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {μ : Measure R} [IsFiniteMeasure μ] {p : ℝ}
  {g : I → R × (D → S) → E}

abbrev law (ν : D → L → Measure S) (ix : I → D → L) (i : I) :=
  Measure.pi (fun j => ν j (ix i j))

def actual (ν : D → L → Measure S) (ix : I → D → L) (g : I → R × (D → S) → E) :=
  SectionBounds.envelope (law ν ix) (fun t : Tests ν => fun i => factors t.val (ix i)) g

theorem actual_lp (ix : I → D → L) (hp : 2 ≤ p)
    (hg : ∀ i, MemLp (g i) (ENNReal.ofReal p) (μ.prod (law ν ix i))) :
    MemLp (actual ν ix g) (ENNReal.ofReal p) μ := by
  have h2 : 2 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  unfold actual
  exact envelope_lp h2 ENNReal.ofReal_ne_top (fun t i => product_unit t.property (ix i)) hg

theorem actual_bounds (ix : I → D → L) (hp : 2 ≤ p)
    (hg : ∀ i, MemLp (g i) (ENNReal.ofReal p) (μ.prod (law ν ix i))) :
    ∀ᵐ r ∂μ, ∀ f, admissible ν f →
      ‖∑ i, ∫ x, (∏ j, f j (ix i j) (x j)) • g i (r,x) ∂law ν ix i‖ ≤ actual ν ix g r := by
  have h2 : 2 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have ha : ∀ (t : Tests ν) i, UnitTest (law ν ix i) (factors t.val (ix i)) :=
    fun t i => product_unit t.property (ix i)
  filter_upwards [dominates_value ha (fun i => (hg i).mono_exponent h2)] with r hr
  exact fun f hf => hr ⟨f,hf⟩

theorem actual_nonneg (ix : I → D → L) (hp : 2 ≤ p)
    (hg : ∀ i, MemLp (g i) (ENNReal.ofReal p) (μ.prod (law ν ix i))) :
    0 ≤ᵐ[μ] actual ν ix g := by
  obtain ⟨t⟩ := tests_exist ν
  filter_upwards [actual_bounds ix hp hg] with r hr
  exact (norm_nonneg _).trans (hr t.val t.property)

end SomeBounds.Decoupling.SectionBounds
end

-- SectionFinal.lean

/-!
# The mixed power comparison with the actual test supremum

The only analytic hypothesis on each kernel is membership in Lᵖ
for its own product law, p at least two. No regularity of a
supremum is an input. The term on the right uses every admissible
test on the original observations.
-/

open Finset MeasureTheory Filter
open scoped Classical ENNReal Topology
noncomputable section
namespace SomeBounds.Decoupling.SectionBounds

open FiniteCells
variable {D L S : Type*} [Fintype D] [Fintype L] [MeasurableSpace S]
  {ν : D → L → Measure S} [∀ j i, IsProbabilityMeasure (ν j i)]

variable {Z Y E I C T J K : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [Fintype C] [Fintype J] [Fintype K]
  [Nonempty T] {η : Measure Z} [IsFiniteMeasure η] {ρ : Measure Y} [IsProbabilityMeasure ρ]
  {g : I → (Z × Y) × (D → S) → E} {p : ℝ} {u : D → L → S → C}

theorem actual_power (ix : I → D → L) (hp : 2 ≤ p)
    (hg : ∀ i, MemLp (g i) (ENNReal.ofReal p) ((η.prod ρ).prod (law ν ix i))) :
    Integrable (fun z => (∫ y, actual ν ix g (z,y) ∂ρ) ^ p) η := by
  have hp0 : 0 < p := by linarith
  have h1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr (by linarith)
  have hm := mean_lp h1 ENNReal.ofReal_ne_top (actual_lp ix hp hg)
  have hi := hm.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp0.le] at hi
  refine hi.congr ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (p := fun r => 0 ≤ actual ν ix g r)
    (actual_nonneg ix hp hg)] with z hz
  exact congrArg (fun b : ℝ => b ^ p) (Real.norm_of_nonneg (integral_nonneg_of_ae hz))

set_option maxHeartbeats 640000 in
theorem actual_comparison (R : Cells Z K) (M : Cells Y J) (ix : I → D → L)
    (hp : 2 ≤ p)
    (hg : ∀ i, MemLp (g i) (ENNReal.ofReal p) ((η.prod ρ).prod (law ν ix i)))
    (hu : ∀ j i c, MeasurableSet (u j i ⁻¹' {c}))
    (v : T → D → L → C → ℝ)
    (hv : ∀ t j, (∑ i, ∑ c, (ν j i).real (u j i ⁻¹' {c}) * v t j i c ^ 2) ≤ 1) :
    (∑ k, η.real (R.atIndex k) * (∑ j, ρ.real (M.atIndex j) *
      best (η.prod ρ) (R.atIndex k ×ˢ M.atIndex j)
        (fun i d => ν d (ix i d)) (fun i d => u d (ix i d)) g
        (fun t i z => ∏ d, v t d (ix i d) (z d))) ^ p) ≤
      ∫ z, (∫ y, actual ν ix g (z,y) ∂ρ) ^ p ∂η := by
  have h1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr (by linarith)
  have hb : Dominates (η.prod ρ) (fun i d => ν d (ix i d)) (fun i d => u d (ix i d)) g
      (fun t i z => ∏ d, v t d (ix i d) (z d)) (actual ν ix g) := by
    refine product_envelope ix hu v hv fun f hf => ?_
    filter_upwards [actual_bounds ix hp hg] with r hr
    exact hr f hf
  exact mixed_power R M (by linarith : 1 ≤ p) (fun i d => hu d (ix i d))
    (fun i => (hg i).integrable h1) ((actual_lp ix hp hg).integrable h1) hb
    (actual_power ix hp hg)

end SomeBounds.Decoupling.SectionBounds
end

-- WeightProof.lean

/-!
# A product of weights for the fixed, tested and summed slots

Exchange a new coordinate with the previous coordinate in a finite sum.
The same identity handles all three insertions, including weights of zero.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ProductWeights
open BanachMoments ExplicitRows

section Exchange
variable {D A E : Type*} [Fintype D] [Fintype A] [AddCommGroup E] [Module ℝ E]

def pair (w : D → A → ℝ) (h : (D → A) → E) :=
  ∑ x, (∏ j, w j (x j)) • h x

def point (a : A) (b : A) : ℝ := if b = a then 1 else 0

theorem start (z : D → A) (h : (D → A) → E) : pair (fun d => point (z d)) h = h z := by
  unfold pair
  rw [sum_eq_single z]
  · simp [point]
  · intro x _ hx
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
    rw [prod_eq_zero (mem_univ j) (by simp [point,hj]),zero_smul]
  · simp

def swapAt (d : D) : ((D → A) × A) ≃ ((D → A) × A) where
  toFun p := (Function.update p.1 d p.2, p.1 d)
  invFun p := (Function.update p.1 d p.2, p.1 d)
  left_inv p := by simp
  right_inv p := by simp

omit [Fintype A] in
lemma exchange (w : D → A → ℝ) (d : D) (b : A → ℝ) (x : D → A) (a : A) :
    (∏ j, w j (x j)) * b a =
      w d (x d) * ∏ j, Function.update w d b j (Function.update x d a j) := by
  rw [← mul_prod_erase _ (fun j => w j (x j)) (mem_univ d),
    ← mul_prod_erase _ (fun j => Function.update w d b j (Function.update x d a j)) (mem_univ d)]
  simp only [Function.update_self,mul_assoc]
  rw [mul_comm _ (b a)]
  exact congrArg (fun r => w d (x d) * (b a * r)) (prod_congr rfl fun j hj =>
    by simp [(mem_erase.mp hj).1])

theorem replace_weight (w : D → A → ℝ) (d : D) (b : A → ℝ) (h : (D → A) → E)
    (hw : ∑ a, w d a = 1) :
    pair w (fun z => ∑ a, b a • h (Function.update z d a)) =
      pair (Function.update w d b) h := by
  let G := fun p : (D → A) × A =>
    (w d p.2 * ∏ j, Function.update w d b j (p.1 j)) • h p.1
  calc
    _ = ∑ p, G (swapAt d p) := by
      rw [Fintype.sum_prod_type]
      unfold pair
      refine sum_congr rfl fun z _ => ?_
      rw [Finset.smul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [smul_smul,exchange]
      rfl
    _ = ∑ p, G p := (swapAt d).sum_comp G
    _ = _ := by
      rw [Fintype.sum_prod_type]
      unfold pair
      refine sum_congr rfl fun x _ => ?_
      simp only [G,← Finset.sum_smul,← Finset.sum_mul,hw,one_mul]

end Exchange

variable {D L C E : Type*} [Fintype D] [Fintype L] [Fintype C]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def graph (x : L → C) (a : L × C) : ℝ := point (x a.1) a.2

def tilt (P : Marginals D L C) (d : D) (u : L → C → ℝ) (a : L × C) :=
  P.mass d a.1 a.2 * u a.1 a.2

variable (P : Marginals D L C) (w : D → L × C → ℝ) (d : D)
  (h : ArraySpace D L C E) (hw : ∑ a, w d a = 1)

include hw in
theorem fix_one (i : L) (c : C) :
    pair w ((P.row (E := E) d).put i c h) = pair (Function.update w d (point (i,c))) h := by
  rw [← replace_weight _ _ _ _ hw]
  simp only [point,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',mem_univ,ite_true]
  rfl

include hw in
theorem test_one (u : L → C → ℝ) :
    pair w ((P.row (E := E) d).test u h) = pair (Function.update w d (tilt P d u)) h := by
  rw [← replace_weight _ _ _ _ hw]
  apply congrArg (pair w)
  funext z
  simp only [Row.test,LinearMap.sum_apply,Finset.sum_apply,LinearMap.smul_apply,
    Pi.smul_apply,Fintype.sum_prod_type]
  rfl

include hw in
theorem sum_one (x : L → C) :
    pair w ((P.row (E := E) d).sumMap x h) = pair (Function.update w d (graph x)) h := by
  rw [← replace_weight _ _ _ _ hw]
  apply congrArg (pair w)
  funext z
  simp only [Row.sumMap,LinearMap.sum_apply,Finset.sum_apply,Fintype.sum_prod_type,
    graph,point,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',mem_univ,ite_true]
  rfl

end SomeBounds.Decoupling.ProductWeights
end

/-!
# One test per slot, shared by all tuples of labels

All tests can be defined on every slot by setting unused entries to zero.
Fixing a label and code replaces the starting entry in one slot. Testing
adds that slot to the list of freely chosen functions.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ProductWeights
open BanachMoments ExplicitRows

variable {D L C E : Type*} [Fintype D] [Fintype L] [Fintype C]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (P : Marginals D L C) (z : D → L × C) (ws : List D) (d : D)

abbrev Tests (P : Marginals D L C) :=
  {f : D → L → C → ℝ // ∀ j, (∑ i, ∑ c, P.mass j i c * f j i c ^ 2) ≤ 1}

instance inhabitedTests : Inhabited (Tests P) := ⟨⟨fun _ _ _ => 0, by simp⟩⟩

def coeff (f : Tests P) (j : D) :=
  if j ∈ ws then tilt P j (f.val j) else point (z j)

def family : Set (ArraySpace D L C E → E) :=
  Set.range (fun f : Tests P => pair (coeff P z ws f))

lemma empty_family :
    family (E := E) P z [] = {fun h => h z} := by
  have he (f : Tests P) : (pair (coeff P z [] f) : ArraySpace D L C E → E) = fun h => h z := by
    funext h
    have h0 : coeff P z [] f = fun j => point (z j) := by funext j; simp [coeff]
    rw [h0,start]
  unfold family
  simp only [he,Set.range_const]

variable {ws d}
omit [Fintype D] in
lemma untouched (hd : d ∉ ws) (f : Tests P) : ∑ a, coeff P z ws f d a = 1 := by
  simp only [coeff,hd,↓reduceIte,point]
  rw [sum_eq_single (z d)]
  · simp
  · intro a _ ha
    simp [ha]
  · simp

omit [Fintype D] in
lemma new_point (hd : d ∉ ws) (f : Tests P) (a : L × C) :
    Function.update (coeff P z ws f) d (point a) =
      coeff P (Function.update z d a) ws f := by
  funext j
  by_cases hj : j = d <;> simp [coeff,hj,hd]

theorem individual_family (hd : d ∉ ws) (i : L) (c : C) :
    individual (P.row (E := E) d) i c (family (E := E) P z ws) =
      family P (Function.update z d (i,c)) ws := by
  have he (f : Tests P) :
      (fun h : ArraySpace D L C E => pair (coeff P z ws f) ((P.row (E := E) d).put i c h)) =
        pair (coeff P (Function.update z d (i,c)) ws f) := by
    funext h
    rw [fix_one P _ d h (untouched P z hd f),new_point P z hd]
  ext g
  constructor
  · rintro ⟨_,⟨f,rfl⟩,rfl⟩
    exact ⟨f,(he f).symm⟩
  rintro ⟨f,rfl⟩
  exact ⟨_,⟨f,rfl⟩,(he f).symm⟩

def replace (f : Tests P) (j : D) (u : L → C → ℝ)
    (hu : (∑ i, ∑ c, P.mass j i c * u i c ^ 2) ≤ 1) : Tests P :=
  ⟨Function.update f.val j u,by
    intro k
    by_cases hk : k = j
    · simpa [hk] using hu
    simpa [hk] using f.property k⟩

omit [Fintype D] in
lemma new_test (f : Tests P) (u : L → C → ℝ)
    (hu : (∑ i, ∑ c, P.mass d i c * u i c ^ 2) ≤ 1) :
    Function.update (coeff P z ws f) d (tilt P d u) =
      coeff P z (d :: ws) (replace P f d u hu) := by
  funext j
  by_cases hj : j = d <;> simp [coeff,replace,hj]

theorem testing_family (hd : d ∉ ws) :
    testing (P.row (E := E) d) (family (E := E) P z ws) = family P z (d :: ws) := by
  have he (f : Tests P) (u : (P.row (E := E) d).unit) :
      (fun h : ArraySpace D L C E => pair (coeff P z ws f) ((P.row (E := E) d).test u.val h)) =
        pair (coeff P z (d :: ws) (replace P f d u.val u.property)) := by
    funext h
    rw [test_one P _ d h (untouched P z hd f),new_test P z f u.val u.property]
  ext g
  constructor
  · rintro ⟨_,⟨f,rfl⟩,u,rfl⟩
    exact ⟨_,(he f u).symm⟩
  rintro ⟨f,rfl⟩
  have hr : replace P f d (f.val d) (f.property d) = f := by
    apply Subtype.ext
    simp [replace]
  refine ⟨_,⟨f,rfl⟩,⟨f.val d,f.property d⟩,?_⟩
  have h := he f ⟨f.val d,f.property d⟩
  change _ = pair (coeff P z (d :: ws) (replace P f d (f.val d) (f.property d))) at h
  rw [hr] at h
  exact h.symm

end SomeBounds.Decoupling.ProductWeights
end

/-!
# Average whole rows outside the simultaneous test supremum

A row contributes a graph constraint on its code at each label.
Expanding all rows gives a single product average.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ProductWeights
open BanachMoments ExplicitRows

variable {D L C E : Type*} [Fintype D] [Fintype L] [Fintype C]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (P : Marginals D L C) (z : D → L × C) (ws ms : List D) (X : D → L → C)

def factors (f : Tests P) (j : D) :=
  if j ∈ ms then graph (X j) else coeff P z ws f j

def peak (h : ArraySpace D L C E) :=
  ⨆ f : Tests P, ‖pair (factors P z ws ms X f) h‖

theorem peak_nil (h : ArraySpace D L C E) :
    tested (family P z ws) h = peak P z ws [] X h := by
  unfold tested family peak
  rw [← Set.range_comp]
  have h0 (f : Tests P) : factors P z ws [] X f = coeff P z ws f := by
    funext j
    simp [factors]
  simp only [h0,Function.comp_def,iSup]

variable {ws ms} {d : D}

omit [Fintype D] in
lemma new_row (d : D) (x : L → C) (f : Tests P) :
    Function.update (factors P z ws ms X f) d (graph x) =
      factors P z ws (d :: ms) (Function.update X d x) f := by
  funext j
  by_cases hj : j = d <;> simp [factors,hj]

lemma peak_cons (hd : d ∉ ms) (hw : d ∉ ws) (x : L → C) (h : ArraySpace D L C E) :
    peak P z ws ms X ((P.row (E := E) d).sumMap x h) =
      peak P z ws (d :: ms) (Function.update X d x) h := by
  unfold peak
  refine iSup_congr fun f => ?_
  have hs : ∑ a, factors P z ws ms X f d a = 1 := by
    simp only [factors,hd,↓reduceIte]
    exact untouched P z hw f
  rw [sum_one P _ d h hs,new_row P z X d]

def rowLaw (P : Marginals D L C) (j : D) (x : L → C) :=
  ∏ i, P.mass j i (x i)

theorem integrated_peak (h : ArraySpace D L C E) (hn : ms.Nodup)
    (hw : ∀ j ∈ ms, j ∉ ws) (u : D → L → C) :
    integrated (ms.map P.row) (family P z ws) h =
      total (rowLaw P) ms u (fun Y => peak P z ws ms Y h) := by
  induction ms generalizing h u with
  | nil =>
    rw [List.map_nil,integrated,total_nil,peak_nil P z ws u]
  | cons j js ih =>
    obtain ⟨hd,ht⟩ := List.nodup_cons.mp hn
    rw [List.map_cons,integrated,total_cons _ _ _ hd]
    refine sum_congr rfl fun x _ => ?_
    rw [ih _ ht (fun k hk => hw k (List.mem_cons_of_mem _ hk)) (Function.update u j x)]
    simp only [peak_cons P z _ hd (hw j List.mem_cons_self),smul_eq_mul]
    rfl

end SomeBounds.Decoupling.ProductWeights
end

/-!
# The finite mixed expansion in coordinates

Place each slot in the average, the product of tests, or the list
of fixed observations. On a fixed slot the label is summed and the
code is averaged with the mass of that label.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ProductWeights
open BanachMoments ExplicitRows

variable {D L C E : Type*} [Fintype D] [Fintype L] [Fintype C]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (P : Marginals D L C) (p : ℝ) (h : ArraySpace D L C E)

def value (ms ws : List D) (z : D → L × C) :=
  total (rowLaw P) ms (fun d _ => (z d).2) (fun X => peak P z ws ms X h)

def expand (P : Marginals D L C) (p : ℝ) (h : ArraySpace D L C E) :
    List D → List D → List D → (D → L × C) → ℝ
  | [], ms, ws, z => value P h ms ws z ^ p
  | d :: ds, ms, ws, z =>
    expand P p h ds (d :: ms) ws z + p^(p/2) * expand P p h ds ms (d :: ws) z +
      p^p * ∑ i, ∑ c, P.mass d i c * expand P p h ds ms ws (Function.update z d (i,c))

theorem mixed_coords (ds ms ws : List D) (z : D → L × C) (hn : ds.Nodup) (hm : ms.Nodup)
    (h₁ : ∀ j ∈ ds, j ∉ ms) (h₂ : ∀ j ∈ ds, j ∉ ws) (h₃ : ∀ j ∈ ms, j ∉ ws) :
    mixed p h (ds.map P.row) (ms.map P.row) (family P z ws) = expand P p h ds ms ws z := by
  induction ds generalizing ms ws z with
  | nil =>
    rw [List.map_nil,mixed,expand,value,integrated_peak P z h hm h₃]
  | cons d ds ih =>
    obtain ⟨hd,ht⟩ := List.nodup_cons.mp hn
    have dm := h₁ d List.mem_cons_self
    have dw := h₂ d List.mem_cons_self
    have tm : ∀ j ∈ ds, j ∉ ms := fun j hj => h₁ j (List.mem_cons_of_mem _ hj)
    have tw : ∀ j ∈ ds, j ∉ ws := fun j hj => h₂ j (List.mem_cons_of_mem _ hj)
    have ha : ∀ j ∈ ds, j ∉ d :: ms := by
      intro j hj
      simp only [List.mem_cons,not_or]
      exact ⟨fun he => hd (he ▸ hj),tm j hj⟩
    have hb : ∀ j ∈ d :: ms, j ∉ ws := by
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hx
      · exact dw
      exact h₃ j hx
    have hc : ∀ j ∈ ds, j ∉ d :: ws := by
      intro j hj
      simp only [List.mem_cons,not_or]
      exact ⟨fun he => hd (he ▸ hj),tw j hj⟩
    have he : ∀ j ∈ ms, j ∉ d :: ws := by
      intro j hj
      simp only [List.mem_cons,not_or]
      exact ⟨fun hh => dm (hh ▸ hj),h₃ j hj⟩
    rw [List.map_cons,mixed,expand,testing_family P z dw,← List.map_cons,
      ih _ _ _ ht (List.nodup_cons.mpr ⟨dm,hm⟩) ha tw hb,ih _ _ _ ht hm tm hc he]
    simp only [individual_family P z dw,fun y => ih ms ws y ht hm tm tw h₃]
    rfl

theorem mixed_start (ds : List D) (z : D → L × C) (hn : ds.Nodup) :
    mixed p h (ds.map P.row) [] {fun v => v z} = expand P p h ds [] [] z := by
  have he := mixed_coords P p h ds [] [] z hn (by simp) (by simp) (by simp) (by simp)
  rwa [List.map_nil,empty_family] at he

open FiniteCells

theorem table_formula {S : Type*} [MeasurableSpace S] {n : ℕ}
    {ν : D → Fin n → Measure S} [∀ j i, IsProbabilityMeasure (ν j i)]
    {u : D → Fin n → S → C} {g : (D → Fin n) → (D → S) → E}
    (H : Input ν u g) {ds : List D} (hn : ds.Nodup) (z : D → Fin n × C) :
    formula H ds p z = ((1024:ℝ)^p)^ds.length *
      expand (weights H) p (table ν u g) ds [] [] z := by
  rw [formula,mixed_start _ _ _ _ _ hn]

end SomeBounds.Decoupling.ProductWeights
end

/-!
# Which coordinates are free?

A label is free precisely in an averaged or tested slot.
Only the tested slots have a free code in the inner sum.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ProductWeights
open BanachMoments ExplicitRows

variable {D L C : Type*} {ms ws : List D}

abbrev Free (ms ws : List D) := {j // j ∈ ms ∨ j ∈ ws}
abbrev Weak (ws : List D) := {j // j ∈ ws}

def labelAt (ms : List D) (ws : List D) (i : Free ms ws → L) (j : Weak ws) :=
  i ⟨j.val,Or.inr j.property⟩

variable (z : D → L × C) (X : D → L → C)

def assemble (q : (Free ms ws → L) × (Weak ws → C)) (j : D) : L × C :=
  if hj : j ∈ ws then (labelAt ms ws q.1 ⟨j,hj⟩,q.2 ⟨j,hj⟩)
  else if hm : j ∈ ms then
    (q.1 ⟨j,Or.inl hm⟩, X j (q.1 ⟨j,Or.inl hm⟩))
  else z j

def readFree (ms ws : List D) (a : D → L × C) : (Free ms ws → L) × (Weak ws → C) :=
  (fun j => (a j.val).1,fun j => (a j.val).2)

lemma recover (q : (Free ms ws → L) × (Weak ws → C)) :
    readFree ms ws (assemble z X q) = q := by
  apply Prod.ext
  · funext j
    rcases j with ⟨j,hj⟩
    by_cases h : j ∈ ws
    · simp [readFree,assemble,h,labelAt]
    simp [readFree,assemble,h,hj.resolve_right h]
  funext j
  simp [readFree,assemble,j.property]

lemma injective_assemble :
    Function.Injective (assemble (ms := ms) (ws := ws) z X) :=
  Function.LeftInverse.injective (g := readFree ms ws) (recover z X)

variable [Fintype D] [Fintype L] [Fintype C] (P : Marginals D L C)
  (f : Tests P)

lemma off_image {a : D → L × C}
    (ha : a ∉ Set.range (assemble (ms := ms) (ws := ws) z X)) :
    (∏ j, factors P z ws ms X f j (a j)) = 0 := by
  by_contra hn
  apply ha
  refine ⟨readFree ms ws a,?_⟩
  funext j
  have hj : factors P z ws ms X f j (a j) ≠ 0 :=
    fun h => hn (prod_eq_zero (mem_univ j) h)
  by_cases hw : j ∈ ws
  · simp [assemble,hw,labelAt,readFree]
  by_cases hm : j ∈ ms
  · have he : (a j).2 = X j (a j).1 := by
      by_contra h
      simp [factors,hm,graph,point,h] at hj
    simp [assemble,hw,hm,readFree,← he]
  have he : a j = z j := by
    by_contra h
    simp [factors,hm,coeff,hw,point,h] at hj
  simp [assemble,hw,hm,he]

def jointWeight (ms ws : List D) (i : Free ms ws → L) (c : Weak ws → C) :=
  (∏ j : Weak ws, P.mass j.val (labelAt ms ws i j) (c j)) *
    ∏ j : Weak ws, f.val j.val (labelAt ms ws i j) (c j)

lemma on_image (hd : ∀ j ∈ ms, j ∉ ws)
    (q : (Free ms ws → L) × (Weak ws → C)) :
    jointWeight P f ms ws q.1 q.2 = ∏ j, factors P z ws ms X f j (assemble z X q j) := by
  rw [jointWeight,← prod_mul_distrib]
  refine Fintype.prod_of_injective (fun j : Weak ws => j.val) Subtype.val_injective _ _ ?_ ?_
  · intro j hj
    have hw : j ∉ ws := fun h => hj ⟨⟨j,h⟩,rfl⟩
    by_cases hm : j ∈ ms <;> simp [assemble,hw,hm,factors,graph,point,coeff]
  intro j
  have hm : j.val ∉ ms := fun h => hd _ h j.property
  simp [factors,hm,coeff,j.property,assemble,tilt]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem free_sum (hd : ∀ j ∈ ms, j ∉ ws) (h : ArraySpace D L C E) :
    pair (factors P z ws ms X f) h =
      ∑ i : Free ms ws → L, ∑ c : Weak ws → C,
        jointWeight P f ms ws i c • h (assemble z X (i,c)) := by
  let F := fun q : (Free ms ws → L) × (Weak ws → C) =>
    jointWeight P f ms ws q.1 q.2 • h (assemble z X q)
  refine Eq.trans (b := ∑ q, F q) ?_ (Fintype.sum_prod_type F)
  symm
  refine Fintype.sum_of_injective (assemble z X) (injective_assemble z X) F
    (fun a => (∏ j, factors P z ws ms X f j (a j)) • h a) ?_ ?_
  · intro a ha
    rw [off_image z X P f ha,zero_smul]
  intro q
  exact congrArg (fun r : ℝ => r • h (assemble z X q)) (on_image z X P f hd q)

end SomeBounds.Decoupling.ProductWeights
end

/-!
# Matching the finite supremum with the cell comparison

On a fixed outer cell, only entries of positive tested mass can
contribute. The matching hypothesis concerns precisely these entries.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ProductWeights
open BanachMoments ExplicitRows

open FiniteCells

variable {D L C E : Type*} [Fintype D] [Fintype L] [Fintype C]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {ms ws : List D} (P : Marginals D L C) (z : D → L × C) (X : D → L → C)
  {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  (μ : Measure Ω) (B : Set Ω)
  (ν : Weak ws → L → Measure S) (u : Weak ws → L → S → C)
  (g : (Free ms ws → L) → Ω × (Weak ws → S) → E)

def restrictTest (ws : List D) (t : Tests P) (j : Weak ws) := t.val j.val

omit [Fintype D] in
theorem restrict_unit (hw : ∀ (j : Weak ws) i c, P.mass j.val i c = (ν j i).real (u j i ⁻¹' {c}))
    (t : Tests P) (j : Weak ws) :
    (∑ i, ∑ c, (ν j i).real (u j i ⁻¹' {c}) * restrictTest P ws t j i c ^ 2) ≤ 1 := by
  simpa only [← hw,restrictTest] using t.property j.val

set_option maxHeartbeats 600000 in
theorem peak_best (h : ArraySpace D L C E) (hd : ∀ j ∈ ms, j ∉ ws)
    (hw : ∀ (j : Weak ws) i c, P.mass j.val i c = (ν j i).real (u j i ⁻¹' {c}))
    (he : ∀ (i : Free ms ws → L) (c : Weak ws → C),
      (∏ j : Weak ws, P.mass j.val (labelAt ms ws i j) (c j)) ≠ 0 →
      h (assemble z X (i,c)) = joint μ B (fun j => ν j (labelAt ms ws i j))
        (fun j => u j (labelAt ms ws i j)) (g i) c) :
    peak P z ws ms X h = best μ B (fun i j => ν j (labelAt ms ws i j))
      (fun i j => u j (labelAt ms ws i j)) g
      (fun t i c => ∏ j : Weak ws, restrictTest P ws t j (labelAt ms ws i j) (c j)) := by
  unfold peak best
  refine iSup_congr fun t => congrArg norm ?_
  rw [free_sum z X P t hd,pairing]
  refine sum_congr rfl fun i _ => sum_congr (by ext c; simp) fun c _ => ?_
  simp only [mass,← hw,restrictTest,jointWeight]
  by_cases hc : (∏ j : Weak ws, P.mass j.val (labelAt ms ws i j) (c j)) = 0
  · simp [hc]
  rw [he i c hc]

end SomeBounds.Decoupling.ProductWeights
end

/-!
# Sum over the sampled rows only

Deleting the unused rows removes their arbitrary initial codes.
This gives exactly the outer average needed in the comparison of powers.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ProductWeights
open BanachMoments ExplicitRows

variable {D L C A : Type*}

abbrev OnList (ms : List D) := {j // j ∈ ms}

def extendRows (ms : List D) (u : D → A) (x : OnList ms → A) (j : D) :=
  if hj : j ∈ ms then x ⟨j,hj⟩ else u j

theorem extend_injective (ms : List D) (u : D → A) :
    Function.Injective (extendRows ms u) := by
  intro x y h
  funext j
  simpa [extendRows,j.property] using congrFun h j.val

variable [Fintype D] [Fintype A]

omit [Fintype A] in
theorem support_weight (ms : List D) (u : D → A) (w : D → A → ℝ) (x : OnList ms → A) :
    (∏ j : OnList ms, w j.val (x j)) = weight w ms u (extendRows ms u x) := by
  unfold weight
  refine Fintype.prod_of_injective (fun j : OnList ms => j.val) Subtype.val_injective _ _ ?_ ?_
  · intro j hj
    have ho : j ∉ ms := fun h => hj ⟨⟨j,h⟩,rfl⟩
    simp [cost,extendRows,ho]
  intro j
  simp [cost,extendRows,j.property]

theorem rows_total (ms : List D) (u : D → A) (w : D → A → ℝ) (H : (D → A) → ℝ) :
    total w ms u H = ∑ x : OnList ms → A, (∏ j, w j.val (x j)) * H (extendRows ms u x) := by
  unfold total
  simp only [smul_eq_mul]
  symm
  refine Fintype.sum_of_injective (extendRows ms u) (extend_injective ms u) _ _ ?_ ?_
  · intro a ha
    have hn : extendRows ms u (fun j => a j.val) ≠ a := fun h => ha ⟨_,h⟩
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
    have hm : j ∉ ms := by
      intro h
      simp [extendRows,h] at hj
    have he : a j ≠ u j := by simpa [extendRows,hm] using hj.symm
    rw [weight_miss w u a hm he,zero_mul]
  intro x
  rw [support_weight]

variable [Fintype L] [Fintype C] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (P : Marginals D L C) (h : ArraySpace D L C E)

def rowProb (ms : List D) (x : OnList ms → L → C) := ∏ j, ∏ i, P.mass j.val i (x j i)

def completeRow (ms : List D) (z : D → L × C) := extendRows ms (fun j (_ : L) => (z j).2)

theorem value_rows (ms ws : List D) (z : D → L × C) :
    value P h ms ws z = ∑ x : OnList ms → L → C, rowProb P ms x *
      peak P z ws ms (completeRow ms z x) h := by
  rw [value,rows_total]
  rfl

end SomeBounds.Decoupling.ProductWeights
end

-- WeightPower.lean

/-!
# Compare the actual finite term with the original test supremum

Matching on cells of positive mass suffices. Unused labels on a sampled
row may lie in null cells. The whole row then receives weight zero.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ProductWeights
open BanachMoments ExplicitRows

open FiniteCells SectionBounds

variable {D L C E : Type*} [Fintype D] [Fintype L] [Fintype C]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {ms ws : List D} (P : Marginals D L C)
  {Z Y S K : Type*} [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace S]
  [Fintype K] {η : Measure Z} [IsFiniteMeasure η] {ρ : Measure Y} [IsProbabilityMeasure ρ]
  (R : Cells Z K) (M : Cells Y (OnList ms → L → C))
  {ν : Weak ws → L → Measure S} [∀ j i, IsProbabilityMeasure (ν j i)]
  {u : Weak ws → L → S → C} {p : ℝ}
  {g : (Free ms ws → L) → (Z × Y) × (Weak ws → S) → E}

set_option maxHeartbeats 1200000 in
theorem compare_value (h : ArraySpace D L C E) (z : K → D → L × C) (hd : ∀ j ∈ ms, j ∉ ws)
    (hp : 2 ≤ p)
    (hg : ∀ i, MemLp (g i) (ENNReal.ofReal p) ((η.prod ρ).prod (law ν (labelAt ms ws) i)))
    (hu : ∀ j i c, MeasurableSet (u j i ⁻¹' {c}))
    (hw : ∀ (j : Weak ws) i c, P.mass j.val i c = (ν j i).real (u j i ⁻¹' {c}))
    (hr : ∀ x, rowProb P ms x = ρ.real (M.atIndex x))
    (he : ∀ k, η.real (R.atIndex k) ≠ 0 → ∀ x, ρ.real (M.atIndex x) ≠ 0 →
      ∀ (i : Free ms ws → L) (c : Weak ws → C),
      (∏ j : Weak ws, P.mass j.val (labelAt ms ws i j) (c j)) ≠ 0 →
      h (assemble (z k) (completeRow ms (z k) x) (i,c)) =
        joint (η.prod ρ) (R.atIndex k ×ˢ M.atIndex x)
          (fun j => ν j (labelAt ms ws i j)) (fun j => u j (labelAt ms ws i j)) (g i) c) :
    (∑ k, η.real (R.atIndex k) * value P h ms ws (z k) ^ p) ≤
      ∫ a, (∫ b, actual ν (labelAt ms ws) g (a,b) ∂ρ) ^ p ∂η := by
  have H := actual_comparison R M (labelAt ms ws) hp hg hu
    (restrictTest P ws) (restrict_unit P ν u hw)
  refine Eq.trans_le ?_ H
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : η.real (R.atIndex k) = 0
  · simp only [hk,zero_mul]
  rw [value_rows]
  congr 2
  refine sum_congr (by ext x; simp) fun x _ => ?_
  rw [hr]
  by_cases hx : ρ.real (M.atIndex x) = 0
  · simp only [hx,zero_mul]
  rw [peak_best P _ _ (η.prod ρ) (R.atIndex k ×ˢ M.atIndex x) ν u g h hd hw (he k hk x hx)]

end SomeBounds.Decoupling.ProductWeights
end

-- WeightPartition.lean

/-!
# The two product partitions

The fixed slots contribute one observation each. For each averaged
slot the event fixes the codes of all labels, including unused ones.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ProductWeights
open BanachMoments ExplicitRows

open FiniteCells SectionBounds

variable {D L C S : Type*} [Fintype D] [Fintype L] [Fintype C] [MeasurableSpace S]

def grid {q : D → S → C} (hq : partitioned q) : Cells (D → S) (D → C) where
  atIndex := cell q
  measurable := cell_meas hq
  disjoint := by
    intro a b hab
    refine Set.disjoint_left.mpr fun x hx hy => hab ?_
    exact (show code q x = a from hx).symm.trans hy
  cover := by
    refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ?_
    exact ⟨code q x,rfl⟩

abbrev Fixed (ms ws : List D) := {j // ¬ (j ∈ ms ∨ j ∈ ws)}

variable {ν : D → L → Measure S} [∀ j i, IsProbabilityMeasure (ν j i)]
  {u : D → L → S → C} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : (D → L) → (D → S) → E} (H : Input ν u g) (ms ws : List D)

abbrev sampled (ν : D → L → Measure S) (ms : List D) :=
  rows (fun j : OnList ms => ν j.val)

abbrev outerLaw (ν : D → L → Measure S) (ms ws : List D) (l : Fixed ms ws → L) :=
  Measure.pi (fun j : Fixed ms ws => ν j.val (l j))

def rowGrid (H : Input ν u g) (ms : List D) :=
  grid (row_cells (u := fun j : OnList ms => u j.val) (fun j => H.cells j.val))

def fixedGrid (H : Input ν u g) (ms ws : List D) (l : Fixed ms ws → L) :=
  grid (q := fun j : Fixed ms ws => u j.val (l j)) (fun j => H.cells j.val (l j))

lemma row_probability (x : OnList ms → L → C) :
    rowProb (weights H) ms x = (sampled ν ms).real ((rowGrid H ms).atIndex x) := by
  change _ = (Measure.pi (fun j : OnList ms => Measure.pi (ν j.val))).real
    (cell (fun j => code (u j.val)) x)
  rw [cell_mass]
  exact prod_congr rfl fun j _ => (cell_mass (ν j.val) (u j.val) (x j)).symm

omit [Fintype L] in
lemma fixed_probability (l : Fixed ms ws → L) (k : Fixed ms ws → C) :
    (∏ j : Fixed ms ws, (weights H).mass j.val (l j) (k j)) =
      (outerLaw ν ms ws l).real ((fixedGrid H ms ws l).atIndex k) :=
  (cell_mass (fun j : Fixed ms ws => ν j.val (l j)) (fun j => u j.val (l j)) k).symm

variable {ms ws} {p : ℝ}

set_option maxHeartbeats 1600000 in
theorem table_power (l : Fixed ms ws → L) (z : (Fixed ms ws → C) → D → L × C)
    (G : (Free ms ws → L) → ((Fixed ms ws → S) × (OnList ms → L → S)) × (Weak ws → S) → E)
    (hd : ∀ j ∈ ms, j ∉ ws) (hp : 2 ≤ p)
    (hg : ∀ i, MemLp (G i) (ENNReal.ofReal p) (((outerLaw ν ms ws l).prod (sampled ν ms)).prod
      (law (fun j : Weak ws => ν j.val) (labelAt ms ws) i)))
    (he : ∀ k, (outerLaw ν ms ws l).real ((fixedGrid H ms ws l).atIndex k) ≠ 0 →
      ∀ x, (sampled ν ms).real ((rowGrid H ms).atIndex x) ≠ 0 →
      ∀ (i : Free ms ws → L) (c : Weak ws → C),
      (∏ j : Weak ws, (weights H).mass j.val (labelAt ms ws i j) (c j)) ≠ 0 →
      table ν u g (assemble (z k) (completeRow ms (z k) x) (i,c)) =
        joint ((outerLaw ν ms ws l).prod (sampled ν ms))
          ((fixedGrid H ms ws l).atIndex k ×ˢ (rowGrid H ms).atIndex x)
          (fun j => ν j.val (labelAt ms ws i j)) (fun j => u j.val (labelAt ms ws i j)) (G i) c) :
    (∑ k, (∏ j : Fixed ms ws, (weights H).mass j.val (l j) (k j)) *
      value (weights H) (table ν u g) ms ws (z k) ^ p) ≤
      ∫ a, (∫ b, actual (fun j : Weak ws => ν j.val) (labelAt ms ws) G (a,b) ∂sampled ν ms) ^ p
        ∂outerLaw ν ms ws l := by
  refine Eq.trans_le ?_ (compare_value (weights H) (fixedGrid H ms ws l) (rowGrid H ms)
    (table ν u g) z hd hp hg (u := fun j : Weak ws => u j.val)
    (fun j => H.cells j.val) (fun _ _ _ => rfl) (row_probability H ms) he)
  refine sum_congr (by ext k; simp) fun k _ => ?_
  rw [fixed_probability H ms ws l]

end SomeBounds.Decoupling.ProductWeights
end

-- WeightMerge.lean

/-!
# Reassemble three independent groups in the original slot order

A rectangle pulls back to the three rectangles obtained by restricting
its coordinates. Their probabilities multiply to the original product.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ProductWeights
open BanachMoments ExplicitRows

variable {D S : Type*} {ms ws : List D}

def merge (ms ws : List D)
    (r : ((Fixed ms ws → S) × (OnList ms → S)) × (Weak ws → S)) (j : D) : S :=
  if hw : j ∈ ws then r.2 ⟨j,hw⟩
  else if hm : j ∈ ms then r.1.2 ⟨j,hm⟩
  else r.1.1 ⟨j,not_or.mpr ⟨hm,hw⟩⟩

theorem preimage_box (hd : ∀ j ∈ ms, j ∉ ws) (s : D → Set S) :
    merge ms ws ⁻¹' Set.univ.pi s =
      (Set.univ.pi (fun j : Fixed ms ws => s j.val) ×ˢ
        Set.univ.pi (fun j : OnList ms => s j.val)) ×ˢ
        Set.univ.pi (fun j : Weak ws => s j.val) := by
  ext r
  simp only [Set.mem_preimage,Set.mem_univ_pi,Set.mem_prod]
  constructor
  · intro h
    refine ⟨⟨fun j => ?_,fun j => ?_⟩,fun j => ?_⟩
    · obtain ⟨hm,hw⟩ := not_or.mp j.property
      simpa [merge,hm,hw] using h j.val
    · simpa [merge,hd _ j.property,j.property] using h j.val
    · simpa [merge,j.property] using h j.val
  rintro ⟨⟨ha,hb⟩,hc⟩ j
  by_cases hw : j ∈ ws
  · simpa [merge,hw] using hc ⟨j,hw⟩
  by_cases hm : j ∈ ms
  · simpa [merge,hw,hm] using hb ⟨j,hm⟩
  simpa [merge,hw,hm] using ha ⟨j,not_or.mpr ⟨hm,hw⟩⟩

variable [Fintype D]

lemma sub_product (p : D → Prop) [DecidablePred p] [Fintype (Subtype p)] (w : D → ℝ≥0∞) :
    (∏ j : Subtype p, w j.val) = ∏ j, if p j then w j else 1 := by
  refine Fintype.prod_of_injective (fun j : Subtype p => j.val) Subtype.val_injective _ _ ?_ ?_
  · intro j hj
    exact ite_eq_right fun h => hj ⟨⟨j,h⟩,rfl⟩
  intro j
  exact (ite_eq_left j.property).symm

lemma three_products (hd : ∀ j ∈ ms, j ∉ ws) (w : D → ℝ≥0∞) :
    ((∏ j : Fixed ms ws, w j.val) * ∏ j : OnList ms, w j.val) *
      (∏ j : Weak ws, w j.val) = ∏ j, w j := by
  rw [sub_product (fun j => ¬ (j ∈ ms ∨ j ∈ ws)) w,sub_product (fun j => j ∈ ms) w,
    sub_product (fun j => j ∈ ws) w,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases hm : j ∈ ms
  · simp [hm,hd j hm]
  by_cases hw : j ∈ ws <;> simp [hm,hw]

variable [MeasurableSpace S]

set_option maxHeartbeats 800000 in
theorem merge_law (hd : ∀ j ∈ ms, j ∉ ws) (Q : D → Measure S)
    [∀ j, IsFiniteMeasure (Q j)] :
    MeasurePreserving (merge ms ws)
      (((Measure.pi (fun j : Fixed ms ws => Q j.val)).prod
         (Measure.pi (fun j : OnList ms => Q j.val))).prod
         (Measure.pi (fun j : Weak ws => Q j.val))) (Measure.pi Q) := by
  have hm : Measurable (merge (S := S) ms ws) := by
    apply Measurable.of_eval
    intro j
    by_cases hw : j ∈ ws
    · simp only [merge,hw,↓reduceDIte]
      exact (measurable_pi_apply _).comp measurable_snd
    by_cases ha : j ∈ ms
    · simp only [merge,hw,ha,↓reduceDIte]
      exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)
    simp only [merge,hw,ha,↓reduceDIte]
    exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_fst)
  refine ⟨hm,(Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),preimage_box hd,
    Measure.prod_prod,Measure.prod_prod,Measure.pi_pi,Measure.pi_pi,Measure.pi_pi]
  exact three_products hd (fun j => Q j (s j))

end SomeBounds.Decoupling.ProductWeights
end

-- WeightLaw.lean

/-!
# The selected observations conditional on all the codes

Conditioning a product on a rectangle preserves the product structure.
Given all codes in a row, reading one label therefore gives exactly
that label's law conditional on its own code.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ProductWeights
open BanachMoments ExplicitRows

open FiniteCells
open ProbabilityTheory (cond cond_isProbabilityMeasure)

variable {D S C L : Type*} [Fintype D] [Fintype L] [MeasurableSpace S]

lemma positive_factor (P : D → Measure S) [∀ j, IsProbabilityMeasure (P j)]
    (q : D → S → C) (c : D → C) (hp : (Measure.pi P).real (cell q c) ≠ 0) (j : D) :
    P j (q j ⁻¹' {c j}) ≠ 0 := by
  rw [cell_mass] at hp
  intro hz
  exact hp (prod_eq_zero (mem_univ j) (by simp [mass,Measure.real,hz]))

lemma condition_cells (P : D → Measure S) [∀ j, IsProbabilityMeasure (P j)]
    (q : D → S → C) (c : D → C) :
    cond (Measure.pi P) (cell q c) =
      Measure.pi (fun j => cond (P j) (q j ⁻¹' {c j})) := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [← Measure.pi_pi (fun j => cond (P j) (q j ⁻¹' {c j}))]
  rw [← ENNReal.ofReal_toReal (measure_ne_top (cond (Measure.pi P) (cell q c)) _),
    ← ENNReal.ofReal_toReal (measure_ne_top (Measure.pi (fun j => cond (P j) (q j ⁻¹' {c j}))) _)]
  congr 1
  rw [Measure.pi_pi (fun j => cond (P j) (q j ⁻¹' {c j}))]
  simp only [ProbabilityTheory.cond,rectangle,Measure.pi_pi,smul_apply,smul_eq_mul,
      Measure.restrict_pi_pi,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_prod,
      prod_mul_distrib,prod_inv_distrib]

theorem conditional_eval (P : L → Measure S) [∀ i, IsProbabilityMeasure (P i)]
    (q : L → S → C) (c : L → C) (hp : (Measure.pi P).real (cell q c) ≠ 0) (i : L) :
    MeasurePreserving (Function.eval i) (cond (Measure.pi P) (cell q c))
      (cond (P i) (q i ⁻¹' {c i})) := by
  have hm : ∀ k, IsProbabilityMeasure (cond (P k) (q k ⁻¹' {c k})) :=
    fun k => cond_isProbabilityMeasure (positive_factor P q c hp k)
  rw [condition_cells P q c]
  exact measurePreserving_eval (fun k => cond (P k) (q k ⁻¹' {c k})) i

theorem conditional_selection (ν : D → L → Measure S) [∀ j i, IsProbabilityMeasure (ν j i)]
    (u : D → L → S → C) (X : D → L → C)
    (hp : (rows ν).real (cell (fun j => code (u j)) X) ≠ 0) (l : D → L) :
    MeasurePreserving (selectLabels l) (cond (rows ν) (cell (fun j => code (u j)) X))
      (cond (Measure.pi (laws ν l)) (cell (maps u l) (selectLabels l X))) := by
  have hn (j : D) : (Measure.pi (ν j)).real (cell (u j) (X j)) ≠ 0 :=
    mt (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
      (positive_factor (fun j => Measure.pi (ν j)) (fun j => code (u j)) X hp j)
  have hp₁ : ∀ j, IsProbabilityMeasure (laws ν l j) := fun j =>
    inferInstanceAs (IsProbabilityMeasure (ν j (l j)))
  rw [condition_cells (laws ν l),
    condition_cells (fun j => Measure.pi (ν j))]
  exact measurePreserving_pi _ _ (f := fun j => Function.eval (l j))
    (fun j => conditional_eval (ν j) (u j) (X j) (hn j) (l j))

end SomeBounds.Decoupling.ProductWeights
end

/-!
# From a conditional change of variables to equality of cell averages

First condition the three groups separately. Only the middle group
contains unused labels. Project this group onto the observations read
by the kernel, then reassemble the three groups in the slot order.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ProductWeights
open BanachMoments ExplicitRows

open FiniteCells
open ProbabilityTheory (cond)

variable {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]

lemma cond_prod (η : Measure Z) (ρ : Measure Y) [IsFiniteMeasure η] [IsFiniteMeasure ρ]
    (A : Set Z) (B : Set Y) :
    cond (η.prod ρ) (A ×ˢ B) = (cond η A).prod (cond ρ B) := by
  ext T _
  rw [← ENNReal.ofReal_toReal (measure_ne_top (cond (η.prod ρ) (A ×ˢ B)) _),
    ← ENNReal.ofReal_toReal (measure_ne_top ((cond η A).prod (cond ρ B)) _)]
  congr 1
  simp only [ProbabilityTheory.cond,Measure.prod_prod,Measure.prod_smul_left,
    Measure.prod_smul_right,Measure.prod_restrict,smul_apply,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_inv,mul_inv,mul_assoc]
  exact mul_left_comm _ _ _

variable {D W L C S E A : Type*} [Fintype D] [Fintype L] [Fintype W] [Fintype A]
  [MeasurableSpace S] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (η : Measure Z) [IsProbabilityMeasure η] (B : Set Z)
  (ν : D → L → Measure S) [∀ j i, IsProbabilityMeasure (ν j i)]
  (u : D → L → S → C) (X : D → L → C) (l : D → L)
  (P : W → Measure S) [∀ j, IsProbabilityMeasure (P j)] (q : W → S → C) (c : W → C)
  (Q : A → Measure S) (v : A → S → C) (a : A → C)

set_option maxHeartbeats 800000 in
theorem selected_average
    (hp : (rows ν).real (cell (fun j => code (u j)) X) ≠ 0)
    (Φ : (Z × (D → S)) × (W → S) → (A → S))
    (hΦ : MeasurePreserving Φ
      (((cond η B).prod (cond (Measure.pi (laws ν l)) (cell (maps u l) (selectLabels l X)))).prod
        (cond (Measure.pi P) (cell q c)))
      (cond (Measure.pi Q) (cell v a)))
    (H : (A → S) → E) (hH : StronglyMeasurable H) :
    FiniteCells.average Q v H a =
      joint (η.prod (rows ν)) (B ×ˢ cell (fun j => code (u j)) X) P q
        (fun r => H (Φ ((r.1.1,selectLabels l r.1.2),r.2))) c := by
  have hr := conditional_selection ν u X hp l
  have he := hΦ.comp (((MeasurePreserving.id (cond η B)).prod hr).prod
    (MeasurePreserving.id (cond (Measure.pi P) (cell q c))))
  rw [← cond_prod,← cond_prod] at he
  have ht := integral_map (μ := cond ((η.prod (rows ν)).prod (Measure.pi P))
    ((B ×ˢ cell (fun j => code (u j)) X) ×ˢ cell q c))
    he.measurable.aemeasurable hH.aestronglyMeasurable
  rw [he.map_eq] at ht
  simp only [ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv] at ht
  exact ht

end SomeBounds.Decoupling.ProductWeights
end

-- WeightMatch.lean

/-!
# Identify the table entry with the joint conditional average

Each label tuple determines one new ordering of the arguments of
the original kernel. A label used in several tuples reads the same
sampled observation in all of them.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ProductWeights
open BanachMoments ExplicitRows

open FiniteCells SectionBounds
open ProbabilityTheory (cond)

variable {D S C L E : Type*} [Fintype D] [MeasurableSpace S] {ms ws : List D}

theorem merge_condition (hd : ∀ j ∈ ms, j ∉ ws) (Q : D → Measure S)
    [∀ j, IsProbabilityMeasure (Q j)] (q : D → S → C) (a : D → C) :
    MeasurePreserving (merge ms ws)
      (((cond (Measure.pi (fun j : Fixed ms ws => Q j.val))
          (cell (fun j => q j.val) (fun j => a j.val))).prod
        (cond (Measure.pi (fun j : OnList ms => Q j.val))
          (cell (fun j => q j.val) (fun j => a j.val)))).prod
        (cond (Measure.pi (fun j : Weak ws => Q j.val))
          (cell (fun j => q j.val) (fun j => a j.val))))
      (cond (Measure.pi Q) (cell q a)) := by
  simp only [condition_cells]
  exact merge_law hd (fun j => cond (Q j) (q j ⁻¹' {a j}))

def rowLabel (ms ws : List D) (i : Free ms ws → L) (j : OnList ms) := i ⟨j.val,Or.inl j.property⟩

def fullLabel (l : Fixed ms ws → L) (i : Free ms ws → L) : D → L :=
  merge ms ws ((l,rowLabel ms ws i),labelAt ms ws i)

def regroup (g : (D → L) → (D → S) → E) (l : Fixed ms ws → L) (i : Free ms ws → L)
    (r : ((Fixed ms ws → S) × (OnList ms → L → S)) × (Weak ws → S)) :=
  g (fullLabel l i) (merge ms ws ((r.1.1,selectLabels (rowLabel ms ws i) r.1.2),r.2))

variable [Fintype L] [Fintype C] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ν : D → L → Measure S} [∀ j i, IsProbabilityMeasure (ν j i)]
  {u : D → L → S → C} {g : (D → L) → (D → S) → E} (H : Input ν u g)

set_option maxHeartbeats 2000000 in
omit [Fintype C] in
theorem table_match (hd : ∀ j ∈ ms, j ∉ ws) (l : Fixed ms ws → L)
    (k : Fixed ms ws → C) (z : D → L × C) (hz : ∀ j : Fixed ms ws, z j.val = (l j,k j))
    (x : OnList ms → L → C) (hx : (sampled ν ms).real ((rowGrid H ms).atIndex x) ≠ 0)
    (i : Free ms ws → L) (c : Weak ws → C) :
    table ν u g (assemble z (completeRow ms z x) (i,c)) =
      joint ((outerLaw ν ms ws l).prod (sampled ν ms))
        ((fixedGrid H ms ws l).atIndex k ×ˢ (rowGrid H ms).atIndex x)
        (fun j => ν j.val (labelAt ms ws i j)) (fun j => u j.val (labelAt ms ws i j))
        (regroup g l i) c := by
  let a := assemble z (completeRow ms z x) (i,c)
  have hf (j : Fixed ms ws) : a j.val = (l j,k j) := by
    obtain ⟨hm,hw⟩ := not_or.mp j.property
    simpa only [a,assemble,hm,hw,↓reduceDIte] using hz j
  have hm (j : OnList ms) :
      a j.val = (rowLabel ms ws i j,x j (rowLabel ms ws i j)) := by
    simp [a,assemble,hd _ j.property,j.property,completeRow,extendRows,rowLabel]
  have hw (j : Weak ws) : a j.val = (labelAt ms ws i j,c j) := by
    simp [a,assemble,j.property]
  have hl : Prod.fst ∘ a = fullLabel l i := by
    funext j
    by_cases hj : j ∈ ws
    · have he := hw ⟨j,hj⟩
      simp [fullLabel,merge,hj,show a j = _ from he]
    by_cases hj' : j ∈ ms
    · have he := hm ⟨j,hj'⟩
      simp [fullLabel,merge,hj,hj',show a j = _ from he]
    have he := hf ⟨j,not_or.mpr ⟨hj',hj⟩⟩
    simp [fullLabel,merge,hj,hj',show a j = _ from he]
  let Q := laws ν (Prod.fst ∘ a)
  let q := maps u (Prod.fst ∘ a)
  have hi : ∀ j, IsProbabilityMeasure (Q j) := fun j =>
    inferInstanceAs (IsProbabilityMeasure (ν j (a j).1))
  have ht := merge_condition hd Q q (Prod.snd ∘ a)
  simp only [Q,q,laws,maps,Function.comp_apply,hf,hm,hw] at ht
  have hr := selected_average (outerLaw ν ms ws l) ((fixedGrid H ms ws l).atIndex k)
    (fun j : OnList ms => ν j.val) (fun j => u j.val) x (rowLabel ms ws i)
    (fun j : Weak ws => ν j.val (labelAt ms ws i j)) (fun j => u j.val (labelAt ms ws i j)) c
    Q q (Prod.snd ∘ a) hx (merge ms ws) ht (g (Prod.fst ∘ a)) (H.meas _)
  change FiniteCells.average Q q (g (Prod.fst ∘ a)) (Prod.snd ∘ a) = _
  rw [hr,hl]
  rfl

set_option maxHeartbeats 2000000 in
theorem exact_power {p : ℝ} (hp : 2 ≤ p) (hd : ∀ j ∈ ms, j ∉ ws)
    (hg : ∀ t, MemLp (g t) (ENNReal.ofReal p) (Measure.pi (laws ν t)))
    (l : Fixed ms ws → L) (z : (Fixed ms ws → C) → D → L × C)
    (hz : ∀ k (j : Fixed ms ws), z k j.val = (l j,k j)) :
    (∑ k, (∏ j : Fixed ms ws, (weights H).mass j.val (l j) (k j)) *
      value (weights H) (table ν u g) ms ws (z k) ^ p) ≤
      ∫ a, (∫ b, actual (fun j : Weak ws => ν j.val) (labelAt ms ws) (regroup g l)
        (a,b) ∂sampled ν ms) ^ p ∂outerLaw ν ms ws l := by
  refine table_power H l z (regroup g l) hd hp ?_ ?_
  · intro i
    have hf (j : Fixed ms ws) : fullLabel l i j.val = l j := by
      obtain ⟨hm,hw⟩ := not_or.mp j.property
      simp [fullLabel,merge,hm,hw]
    have hm (j : OnList ms) : fullLabel l i j.val = rowLabel ms ws i j := by
      simp [fullLabel,merge,hd _ j.property,j.property]
    have hw (j : Weak ws) : fullLabel l i j.val = labelAt ms ws i j := by
      simp [fullLabel,merge,j.property]
    have ht := merge_law hd (fun j => ν j (fullLabel l i j))
    simp only [hf,hm,hw] at ht
    have hr := selection_law (fun j : OnList ms => ν j.val) (rowLabel ms ws i)
    have he := ht.comp (((MeasurePreserving.id (outerLaw ν ms ws l)).prod hr).prod
      (MeasurePreserving.id (law (fun j : Weak ws => ν j.val) (labelAt ms ws) i)))
    exact (hg (fullLabel l i)).comp_measurePreserving he
  intro k _ x hx i c _
  exact table_match H hd l k (z k) (hz k) x hx i c

end SomeBounds.Decoupling.ProductWeights
end
