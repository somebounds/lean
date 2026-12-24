import SomeBounds.Decoupling.ExpectedCharge

/-!
# Conditional second moments are section energies

Fix the outside labels and observations. Integrating the unused cells
costs exactly one, including when some individual cells have zero mass.
-/
noncomputable section
open Finset MeasureTheory Real
open scoped Classical ENNReal
namespace SomeBounds.Decoupling.SectionMaximum
open BanachMoments ExplicitRows FiniteCells BlockTests HigherTails LargeTerms

variable {D C S : Type*} [Fintype D] [Fintype C] {n : ℕ}

section Outside
variable (P : Marginals D (Fin n) C) (I : Finset D) (l : D → Fin n)

def agrees (I : Finset D) (l : D → Fin n) (x : Outside I (Fin n) C) :=
  ∀ j : {d // d ∉ I}, (x j).1 = l j

lemma outside_total :
    (∑ x : Outside I (Fin n) C,
      if agrees I l x then outerWeight P I x else 0) = 1 := by
  let w (j : {d // d ∉ I}) (a : Fin n × C) :=
    if a.1 = l j then P.mass j a.1 a.2 else 0
  have hw (j : {d // d ∉ I}) : ∑ a, w j a = 1 := by
    rw [Fintype.sum_prod_type]
    rw [sum_eq_single (l j)]
    · simp [w, P.total]
    · intro b _ hb
      simp [w, hb]
    · simp
  have ht : (∏ j, ∑ a, w j a) = 1 := by simp [hw]
  rw [Fintype.prod_sum] at ht
  refine Eq.trans (sum_congr rfl fun x _ => ?_) ht
  simp only [w, Fintype.prod_ite_zero, outerWeight, agrees]
  have same (p : Prop) (a : ℝ) (d e : Decidable p) :
      @ite ℝ p d a 0 = @ite ℝ p e a 0 :=
    congrArg (fun t : Decidable p => @ite ℝ p t a 0) (Subsingleton.elim d e)
  exact same _ _ _ _

def select (I : Finset D) (l : D → Fin n) (f : Choices I (Fin n) C → ℝ)
    (z : D → Fin n × C) :=
  if agrees I l (fun j => z j) then f (fun j => z j) else 0

lemma select_sum (f : Choices I (Fin n) C → ℝ) :
    (∑ z, fullWeight P z * select I l f z) = ∑ y, weight P I y * f y := by
  rw [← (BlockTests.join I).sum_comp (fun z => fullWeight P z * select I l f z),
    Fintype.sum_prod_type, ← one_mul (∑ y, weight P I y * f y), ← outside_total P I l, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [select, BlockTests.outer, BlockTests.inner, weight_join]
  split <;> simp [mul_assoc]

omit [Fintype D] in
lemma one_partition (P : Marginals D (Fin n) C) (I : Finset D) :
    ∃ J : Finpartition I, ∀ f : Choices I (Fin n) C → ℝ,
      energy P I f = (operatorNorm P J f)^2 := by
  by_cases h : I = ∅
  · subst I
    let x : Choices (∅ : Finset D) (Fin n) C := fun j => False.elim (notMem_empty _ j.property)
    refine ⟨Finpartition.empty (Finset D), fun f => ?_⟩
    rw [empty_norm P _ f x, sq_abs, energy, Fintype.sum_subsingleton _ x]
    simp [BlockTests.weight]
  · refine ⟨Finpartition.indiscrete (show I ≠ ⊥ from h), fun f => ?_⟩
    rw [single_norm P _ rfl f, Real.sq_sqrt (energy_nn P f)]

end Outside

variable [MeasurableSpace S] {ν : D → Fin n → Measure S} [∀ j i, IsProbabilityMeasure (ν j i)]
    {u : D → Fin n → S → C} {g : (D → Fin n) → (D → S) → ℝ}

theorem block_eq (H : Input ν u g) (B : Finset D) (l : D → Fin n) (X : D → Fin n → S) :
    Rows.block ν coord univ B (squares ν u g) l X =
      energy (weights H) (univ \ B) (fun y => table ν u g
        (BlockTests.join (univ \ B) (fun j => pick l (encode u X) j, y))) := by
  let I : Finset D := univ \ B
  let x : Outside I (Fin n) C := fun j => pick l (encode u X) j
  let f (y : Choices I (Fin n) C) := table ν u g (BlockTests.join I (x,y)) ^ 2
  have h := select_sum (weights H) I l f
  rw [sum_law H (select I l f)] at h
  refine Eq.trans ?_ h
  unfold Rows.block row Rows.cell
  rw [sum_filter]
  refine sum_congr rfl fun k _ => ?_
  have ha (Y : D → Fin n → S) :
      agrees I l (fun j => pick k (encode u Y) j) ↔ ∀ j ∈ B, coord j k = coord j l := by
    constructor
    · exact fun he j hj => he ⟨j, by simp [I,hj]⟩
    · exact fun he j => he j (by simpa [I] using j.property)
  by_cases hk : ∀ j ∈ B, coord j k = coord j l
  · rw [ite_eq_left hk]
    refine integral_congr_ae (Filter.Eventually.of_forall fun Y => ?_)
    change table ν u g (pick k (encode u (Rows.draw I X Y))) ^ 2 =
      select I l f (pick k (encode u Y))
    unfold select
    split
    case isFalse hfalse => exact False.elim (hfalse ((ha Y).mpr hk))
    have he : pick k (encode u (Rows.draw I X Y)) =
        BlockTests.join I (x, fun j => pick k (encode u Y) j) := by
      funext j
      by_cases hj : j ∈ I
      · simp [BlockTests.join, pick, encode, Rows.draw, hj]
      · have hkl : k j = l j := hk j (by simpa [I] using hj)
        simp [BlockTests.join, x, pick, encode, Rows.draw, hj, hkl]
    exact congrArg (fun z => table ν u g z ^ 2) he
  · simp only [ite_eq_right hk, select, ha, integral_zero]

end SomeBounds.Decoupling.SectionMaximum
