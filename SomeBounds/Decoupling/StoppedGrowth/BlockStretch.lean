import SomeBounds.Decoupling.StoppedGrowth.BlockPath

/-!
# Lengthening the rows for the fresh block

After decoupling the fresh terms their rows can be longer than the
independent rows used to measure the old kernel. Partition a longer
row into equal blocks and use the triangle inequality.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

variable {J I E : Type*} [Fintype J] [Fintype I] [MeasurableSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {p : ℝ} {g : (J → E) → ℝ}

lemma total_power [Nonempty I] (hp : 1 ≤ p) (v : I → ℝ) :
    |∑ i, v i|^p ≤ (Fintype.card I : ℝ)^p * 𝔼 i, |v i|^p := by
  have he := Real.rpow_le_rpow (abs_nonneg _) (abs_sum_le_sum_abs v univ) (zero_le_one.trans hp)
  rw [← Fintype.card_mul_expect (fun i => |v i|), Real.mul_rpow (by positivity)
    (expect_nonneg fun _ _ => abs_nonneg _)] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (FiniteOrder.convex_power hp (fun i => |v i|) (fun _ => abs_nonneg _)) (by positivity))

lemma Kernel.expand (I : Type*) [Fintype I] [Nonempty I]
    (hg : Kernel μ p g) (hp : 1 ≤ p) :
    moment (iid I μ) p (box I g) ≤ (Fintype.card (J → I) : ℝ)^p * moment μ p g := by
  have h := hg.terms I
  let ν := fun (_ : J) (_ : I) => μ
  have hi (k : J → I) : Integrable (fun x => |term I g k x|^p) (law ν) := by
    simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal (zero_le_one.trans hp)] using
      (h.lp k).integrable_norm_rpow'
  have he : (∫ x, 𝔼 k : J → I, |term I g k x|^p ∂law ν) = moment μ p g := by
    rw [expectation hi]
    change (𝔼 k : J → I, energy ν p (term I g k)) = _
    simp only [ν,hg.each,Fintype.expect_const]
  rw [← he,← integral_const_mul]
  exact integral_mono (h.power_int hp univ) ((expectation_int hi).const_mul _) fun x =>
    total_power hp (fun k => term I g k x)

theorem Kernel.stretch (I B : Type*) [Fintype I] [Fintype B] [Nonempty I]
    (hg : Kernel μ p g) (hp : 1 ≤ p) :
    moment (iid (I × B) μ) p (box (I × B) g) ≤
    ((Fintype.card I : ℝ)^Fintype.card J)^p * moment (iid B μ) p (box B g) := by
  have he := (hg.blocks B hp).expand I hp
  rwa [hg.product I B hp,Fintype.card_fun,Nat.cast_pow] at he

lemma power_D (I : Type*) [Fintype I] (μ : Measure E) (g : (J → E) → ℝ) (hp : 1 ≤ p) :
    D I μ p g ^ p = moment (iid I μ) p (box I g) :=
  Real.rpow_inv_rpow (integral_nonneg fun _ => by positivity) (zero_lt_one.trans_le hp).ne'

theorem Kernel.extend (hg : Kernel μ p g) (hp : 1 ≤ p) {b n L : ℕ}
    (hL : 0 < L) (hn : n ≤ L * b) :
    moment (iid (Fin n) μ) p (box (Fin n) g) ≤
    ((L : ℝ)^Fintype.card J)^p * moment (iid (Fin b) μ) p (box (Fin b) g) := by
  let : NeZero L := ⟨hL.ne'⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card (Fin L × Fin b) by simpa using hn)
  have ht := Real.rpow_le_rpow (D_nonneg _ _ _ _) (hg.mono hp e) (zero_le_one.trans hp)
  rw [power_D _ _ _ hp,power_D _ _ _ hp] at ht
  have hh := hg.stretch (Fin L) (Fin b) hp
  rw [Fintype.card_fin] at hh
  exact ht.trans hh

end SomeBounds.Decoupling.StoppedBlocks
end
