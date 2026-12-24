import SomeBounds.Decoupling.TableTransfer.SliceTotal

/-!
# Finite product laws and the summed scalar moment

The reduction leaves a moment-free estimate for the means inside the
mixed coefficients. The scalar partition scales and tail theorems use
exactly the summed expression on the right.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ScalarSections
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails

variable {D C : Type*} [Fintype D] [Fintype C] {n : ℕ}
  (P : Marginals D (Fin n) C) (h : ArraySpace D (Fin n) C ℝ) (z : D → Fin n × C)
  {ds : List D} {p R : ℝ}

lemma length_full (hn : ds.Nodup) (hs : ∀ j, j ∈ ds) :
    ds.length = Fintype.card D := by
  have he : ds.toFinset = univ := by ext; simp [hs]
  rw [← List.toFinset_card_of_nodup hn,he,card_univ]

set_option maxHeartbeats 800000 in
theorem reduction (hp : 2 ≤ p) (hr : 1 ≤ R) (hc : Canonical P h)
    (hu : Mixed P h z p R) (hn : ds.Nodup) (hs : ∀ j, j ∈ ds) :
    ProductWeights.expand P p h ds [] [] z ≤
      3 ^ Fintype.card D * (R ^ p * budget P h p) := by
  have ht := count_splits P h z hp hr hc hu 0 ds [] [] hn
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp [length_full hn hs])
  rw [amount,initial _ _ _ _ hs,length_full hn hs] at ht
  simp only [priceFactor,List.length_nil,Nat.cast_zero,zero_div,add_zero,
    Real.rpow_zero,Real.one_rpow,one_mul] at ht
  exact ht

theorem finite_table (hp : 2 ≤ p) (hc : Canonical P h) (hn : ds.Nodup)
    (hs : ∀ j, j ∈ ds) :
    BanachMoments.average (ds.map P.row) (fun g : ArraySpace D (Fin n) C ℝ => ‖g z‖ ^ p) h ≤
      ((1024:ℝ)^p) ^ Fintype.card D * ProductWeights.expand P p h ds [] [] z := by
  have hm := finite_moment P ds hn hp h (fun d _ => hc d) z
  rw [length_full hn hs] at hm
  have hs' : (ds.map (P.row (E := ℝ))).Pairwise Compatible := by
    rw [List.pairwise_map]
    exact hn.imp fun h' => distinct P h'
  have ht : Represents ((normSeminorm ℝ ℝ).comp (LinearMap.proj z))
      {fun a : ArraySpace D (Fin n) C ℝ => a z} := by
    refine ⟨Set.singleton_nonempty _,fun a b => ?_⟩
    simp only [Set.mem_singleton_iff,forall_eq]
    rfl
  rw [← mixed_start _ _ _ _ _ hn,mixed_eq _ _ _ _ ht]
  exact hm.trans (mul_le_mul_of_nonneg_left
    (expand_ordered _ _ (by linarith : 0 ≤ p) hs') (by positivity))

def constant (D : Type*) [Fintype D] (R : ℝ) := (3072 : ℝ) ^ Fintype.card D * R

lemma constant_ge (hr : 1 ≤ R) : 1 ≤ constant D R :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hr

lemma absorb (hp : 2 ≤ p) (hr : 1 ≤ R) {b : ℝ} (hb : 0 ≤ b) (d : ℕ) :
    ((1024:ℝ)^p) ^ d * (3 ^ d * (R ^ p * b)) ≤ ((3072:ℝ)^d * R)^p * b := by
  have he : (3:ℝ) ^ d ≤ (3 ^ d : ℝ) ^ p :=
    Real.self_le_rpow_of_one_le (one_le_pow₀ (by norm_num)) (by linarith)
  have hr₀ : 0 ≤ R := by linarith
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (by positivity))
    (by positivity : 0 ≤ ((1024:ℝ)^p)^d)).trans_eq ?_
  rw [show (3072:ℝ) = 1024 * 3 by norm_num,mul_pow,Real.mul_rpow (by positivity) hr₀,
    Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1024),
    mul_comm (d : ℝ) p,Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1024)]
  ring

variable [MeasurableSpace C] [MeasurableSingletonClass C]
  (ν : D → Fin n → Measure C) [∀ j i, IsProbabilityMeasure (ν j i)]

lemma table_law {L : Type*} [Fintype L] (Q : Marginals D L C)
    (g : ArraySpace D L C ℝ) (y : D → L × C)
    (μ : D → L → Measure C) [∀ j i, IsProbabilityMeasure (μ j i)]
    (hw : ∀ j i a, Q.mass j i a = (μ j i).real {a}) (hn : ds.Nodup) (hs : ∀ j, j ∈ ds)
    (p : ℝ) :
    Integrable (fun X => ‖statistic g X‖ ^ p) (rows μ) ∧
    (∫ X, ‖statistic g X‖ ^ p ∂rows μ) =
      BanachMoments.average (ds.map Q.row) (fun f : ArraySpace D L C ℝ => ‖f y‖ ^ p) g := by
  let u := fun (_ : D) (_ : L) => (id : C → C)
  have he : ∀ j i a, MeasurableSet (u j i ⁻¹' {a}) := fun _ _ a => measurableSet_singleton a
  refine ⟨encode_integrable μ he (fun X => ‖statistic g X‖ ^ p),?_⟩
  rw [law_statistic Q g y hn hs (fun a => ‖a‖ ^ p)]
  simp only [hw]
  exact encode_integral μ he (fun X => ‖statistic g X‖ ^ p)

theorem at_p (hp : 2 ≤ p) (hr : 1 ≤ R) (hc : Canonical P h) (hu : Mixed P h z p R)
    (hw : ∀ j i a, P.mass j i a = (ν j i).real {a}) (hn : ds.Nodup) (hs : ∀ j, j ∈ ds) :
    Integrable (fun X => ‖statistic h X‖ ^ p) (rows ν) ∧
    (∫ X, ‖statistic h X‖ ^ p ∂rows ν) ≤ constant D R ^ p * budget P h p := by
  obtain ⟨hi,he⟩ := table_law P h z ν hw hn hs p
  refine ⟨hi,he.trans_le ?_⟩
  have ht := (finite_table P h z hp hc hn hs).trans (mul_le_mul_of_nonneg_left
    (reduction P h z hp hr hc hu hn hs) (by positivity))
  have hb := ht.trans (absorb hp hr (budget_nn P h hp) (Fintype.card D))
  exact hb

theorem summed (hr : 1 ≤ R) (hc : Canonical P h)
    (hu : ∀ p, 2 ≤ p → Mixed P h z p R)
    (hw : ∀ j i a, P.mass j i a = (ν j i).real {a}) (hn : ds.Nodup) (hs : ∀ j, j ∈ ds) :
    Summed P h (rows ν) (statistic h) (constant D R) :=
  fun _ hp => at_p P h z ν hp hr hc (hu _ hp) hw hn hs

end SomeBounds.Decoupling.ScalarSections
end
