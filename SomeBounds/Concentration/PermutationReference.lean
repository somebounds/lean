import SomeBounds.Concentration.PermutationComparisonCountable
import SomeBounds.Interfaces.SymmetrizableAssignment

/-!
# The reference side of the permutation comparison
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
noncomputable section
namespace SomeBounds.PermutationSymmetrization
open IndependentProcesses Symmetrizable
variable {K R Ω : Type*} [Fintype K] [Nonempty K] [MeasurableSpace R]
  [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr] {n : ℕ}

def signCost (Pr : Measure Ω) (φ : ℝ → ℝ) (A : K → ℕ → Fin n → Ω → ℝ) : ℝ≥0∞ :=
  (∑ b : Fin n → Bool, ∫⁻ ω, ⨆ m : ℕ, ENNReal.ofReal (φ (2 * (2 * cD) *
    max (⨆ q : K × Fin (m + 1), Pn fun i => sgn (b i) * A q.1 q.2 i ω) 0)) ∂Pr) / 2 ^ n

private def flipSigns (u : Bool) : (Fin n → Bool) ≃ (Fin n → Bool) :=
  let f (b : Fin n → Bool) (i : Fin n) := if u then !(b i) else b i
  ⟨f, f, (fun b => by funext i; cases u <;> simp [f]),
    (fun b => by funext i; cases u <;> simp [f])⟩

private lemma flip_eq (u : Bool) (b : Fin n → Bool) (i : Fin n) :
    sgn (flipSigns u b i) = sgn u * sgn (b i) := by
  cases u <;> simp [flipSigns, IndependentProcesses.sgn_not, sgn_false, sgn_true]

private lemma sign_max {T : Type*} [Fintype T] [Nonempty T]
    (u : Bool) (b : Fin n → Bool) (X Y : T → Fin n → ℝ) :
    2 * 1 * max (⨆ t, Pn fun i => sgn (b i) *
      (sgn u * (2 * cD) * X t i - sgn u * (2 * cD) * Y t i)) 0 =
    2 * (2 * cD) * max (⨆ t, Pn fun i => sgn (flipSigns u b i) * (X t i - Y t i)) 0 := by
  have hp : 0 ≤ 2 * cD := by linarith [cD_ge]
  let a (t : T) := Pn fun i => sgn (flipSigns u b i) * (X t i - Y t i)
  have e (t : T) : (Pn fun i => sgn (b i) *
      (sgn u * (2 * cD) * X t i - sgn u * (2 * cD) * Y t i)) = 2 * cD * a t := by
    unfold a
    rw [← Pn_smul]
    congr 1
    funext i
    rw [flip_eq]
    ring
  have em : (⨆ t, 2 * cD * a t) = 2 * cD * ⨆ t, a t :=
    test_max (fun x => 2 * cD * x) (fun _ _ h => mul_le_mul_of_nonneg_left h hp) a
  simp_rw [e]
  rw [em, mul_one, mul_assoc 2 (2 * cD), mul_max_of_nonneg _ _ hp, mul_zero]

lemma reference_sign (W : Fin n → Ω → R) (D : K → Fin n → Ω → Bool)
    (hw : ∀ i, Measurable (W i)) (hd : ∀ k i, Measurable (D k i))
    (hind : iIndepFun (fun i ω => (W i ω, fun k => D k i ω)) Pr)
    (ψ : Fin n → K → ℕ → R → Bool → ℝ) (c : Fin n → K → ℕ → ℝ)
    (hm : ∀ i k j, Measurable fun p : R × Bool => ψ i k j p.1 p.2)
    (hi : ∀ i k j, Integrable (fun ω => ψ i k j (W i ω) (D k i ω)) Pr)
    (φ : ℝ → ℝ) (hc : ConvexOn ℝ (Set.Ici 0) φ) (hmono : MonotoneOn φ (Set.Ici 0))
    (hp : ∀ y, 0 ≤ y → 0 ≤ φ y) (u : Bool) :
    upperLoss Pr φ (fun k j i ω => sgn u * (2 * cD) * (ψ i k j (W i ω) (D k i ω) -
      ∫ z, ψ i k j (W i z) (D k i z) ∂Pr)) ≤
    signCost Pr φ (fun k j i ω => ψ i k j (W i ω) (D k i ω) - c i k j) := by
  obtain ⟨_,_,_,_,_,_,h⟩ := independent_assignment Pr W D hw hd hind
  have hs := (h (fun i k j x d => sgn u * (2 * cD) * ψ i k j x d)
    (fun i k j => sgn u * (2 * cD) * c i k j)
    (fun i k j => measurable_const.mul (hm i k j))
    (fun i k j => (hi i k j).const_mul _)).1 φ hc hmono hp
  let Z (b : Fin n → Bool) := ∫⁻ ω, ⨆ m : ℕ, ENNReal.ofReal (φ (2 * (2 * cD) *
    max (⨆ q : K × Fin (m + 1), Pn fun i =>
      sgn (b i) * (ψ i q.1 q.2 (W i ω) (D q.1 i ω) - c i q.1 q.2)) 0)) ∂Pr
  unfold upperLoss
  change _ ≤ (∑ b, Z b) / 2 ^ n
  rw [← (flipSigns u).sum_comp Z]
  simp only [integral_const_mul] at hs
  simp only [mul_sub (sgn u * (2 * cD))]
  refine hs.trans_eq ?_
  congr 1
  refine sum_congr rfl fun b _ => lintegral_congr fun ω => ?_
  refine iSup_congr fun m => ?_
  exact congrArg (fun v => ENNReal.ofReal (φ v)) (sign_max u b
    (fun q : K × Fin (m + 1) => fun i => ψ i q.1 q.2 (W i ω) (D q.1 i ω))
    (fun q => fun i => c i q.1 q.2))
end SomeBounds.PermutationSymmetrization
