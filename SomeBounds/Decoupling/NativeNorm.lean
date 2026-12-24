import SomeBounds.Decoupling.NativePair

/-!
# The ordinary partition norm and its L² continuity
-/
noncomputable section
open Finset MeasureTheory Real
open scoped Classical ENNReal
namespace SomeBounds.Decoupling.NativeSections
open BanachMoments ExplicitRows FiniteCells BlockTests HigherTails

variable {D S : Type*} [MeasurableSpace S] {I : Finset D} {n : ℕ}

variable {C : Type*} [Fintype C] {ν : D → Fin n → Measure S}
    [∀ j k, IsProbabilityMeasure (ν j k)] {q : S → C} {P : Marginals D (Fin n) C}

def tests (ν : D → Fin n → Measure S) (J : Finpartition I) :=
  {f : ∀ b : J.parts, Test b.val n S // ∀ b, UnitBall ν b.val (f b)}

instance (J : Finpartition I) : Nonempty (tests ν J) :=
  ⟨⟨fun _ _ _ => 0, fun _ => ⟨fun _ => memLp_const (0:ℝ), by simp⟩⟩⟩

/-- The sum over labels is inside the supremum. Each block test has one
L² budget across all its labels, with no restriction to a partition of S. -/
def normJ (ν : D → Fin n → Measure S) (J : Finpartition I) (h : Test I n S) :=
  ⨆ f : tests ν J, |evaluate ν J h f.val|

def squareSum (ν : D → Fin n → Measure S) (h : Test I n S) :=
  ∑ l, ∫ x, h l x ^ 2 ∂law ν I l

omit [∀ j k, IsProbabilityMeasure (ν j k)] in
lemma squareSum_nn (h : Test I n S) : 0 ≤ squareSum ν h :=
  sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

omit [∀ j k, IsProbabilityMeasure (ν j k)] in
lemma normJ_nn (J : Finpartition I) (h : Test I n S) :
    0 ≤ normJ ν J h := Real.iSup_nonneg fun _ => abs_nonneg _

variable {h k : Test I n S} {J : Finpartition I}

/-- Integrate the inequality (h - a t)² ≥ 0 with a the pairing. -/
lemma evaluate_le (hh : ∀ l, MemLp (h l) 2 (law ν I l))
    {f : ∀ b : J.parts, Test b.val n S} (hf : ∀ b, UnitBall ν b.val (f b)) :
    |evaluate ν J h f| ≤ √(squareSum ν h) := by
  let t := productTest J f
  let a := evaluate ν J h f
  have ht : UnitBall ν I t := product_unit ν J hf
  have hb (l : I → Fin n) :
      2*a * (∫ x, h l x * t l x ∂law ν I l) - a^2 * (∫ x, t l x ^ 2 ∂law ν I l) ≤
      ∫ x, h l x ^ 2 ∂law ν I l := by
    have hi : Integrable (fun x => h l x * t l x) (law ν I l) :=
      (hh l).integrable_mul (ht.lp l)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hi.const_mul (2*a)) ((ht.lp l).integrable_sq.const_mul (a^2))]
    exact integral_mono ((hi.const_mul _).sub ((ht.lp l).integrable_sq.const_mul _))
      (hh l).integrable_sq fun x => by
        change 2*a * (h l x * t l x) - a^2 * t l x^2 ≤ h l x^2
        nlinarith [sq_nonneg (h l x - a * t l x)]
  have hc := sum_le_sum (s := univ) fun l _ => hb l
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at hc
  change 2*a*a - a^2 * squareSum ν t ≤ squareSum ν h at hc
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  change a^2 ≤ _
  have hu : a^2 * squareSum ν t ≤ a^2 := mul_le_of_le_one_right (sq_nonneg a) ht.bound
  linarith

lemma test_le_normJ (hh : ∀ l, MemLp (h l) 2 (law ν I l))
    {f : ∀ b : J.parts, Test b.val n S} (hf : ∀ b, UnitBall ν b.val (f b)) :
    |evaluate ν J h f| ≤ normJ ν J h := by
  exact le_ciSup (f := fun u : tests ν J => |evaluate ν J h u.val|)
    ⟨√(squareSum ν h),by rintro _ ⟨u,rfl⟩; exact evaluate_le hh u.property⟩ ⟨f,hf⟩

lemma normJ_le (J : Finpartition I) (hh : ∀ l, MemLp (h l) 2 (law ν I l)) :
    normJ ν J h ≤ √(squareSum ν h) :=
  ciSup_le fun f => evaluate_le hh f.property

lemma normJ_sub (J : Finpartition I) (hh : ∀ l, MemLp (h l) 2 (law ν I l))
    (hk : ∀ l, MemLp (k l) 2 (law ν I l)) :
    normJ ν J h - normJ ν J k ≤ √(squareSum ν (h-k)) := by
  rw [sub_le_iff_le_add]
  refine ciSup_le fun f => ?_
  have ht := product_unit ν J f.property
  have he : evaluate ν J h f.val - evaluate ν J k f.val = evaluate ν J (h-k) f.val := by
    rw [evaluate,evaluate,evaluate,← sum_sub_distrib]
    refine sum_congr rfl fun l _ => ?_
    simp only [Pi.sub_apply,sub_mul]
    exact (integral_sub ((hh l).integrable_mul (ht.lp l))
      ((hk l).integrable_mul (ht.lp l))).symm
  refine le_trans (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub
    (evaluate ν J h f.val) (evaluate ν J k f.val))) ?_
  rw [he]
  exact add_le_add (evaluate_le (h := h-k) (fun l => (hh l).sub (hk l)) f.property)
    (test_le_normJ hk f.property)

lemma normJ_dist (J : Finpartition I) (hh : ∀ l, MemLp (h l) 2 (law ν I l))
    (hk : ∀ l, MemLp (k l) 2 (law ν I l)) :
    |normJ ν J h - normJ ν J k| ≤ √(squareSum ν (h-k)) := by
  refine abs_sub_le_iff.mpr ⟨normJ_sub J hh hk, ?_⟩
  have he : squareSum ν (k-h) = squareSum ν (h-k) := by
    simp only [squareSum,Pi.sub_apply,sub_sq_comm (k _ _) (h _ _)]
  rw [← he]
  exact normJ_sub J hk hh

/-- For a kernel constant on grid cells the two norms agree exactly. -/
theorem Grid.norm_eq (hp : Grid ν q P) (J : Finpartition I) (v : Choices I (Fin n) C → ℝ) :
    normJ ν J (lift q v) = BlockTests.operatorNorm P J v := by
  refine le_antisymm (ciSup_le fun f => ?_) ?_
  · rw [hp.pair_step J v f.property]
    exact BlockTests.test_le P J v (fun b => hp.project_unit (f.property b))
  let := (BlockTests.unit_nonempty P J).to_subtype
  refine ciSup_le fun f => ?_
  rw [← hp.pair_lift J v f.val]
  exact test_le_normJ (hp.lift_lp v) (fun b => hp.lift_unit (f.val b) (f.property b))

end SomeBounds.Decoupling.NativeSections
