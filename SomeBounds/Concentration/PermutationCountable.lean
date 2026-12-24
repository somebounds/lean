import SomeBounds.Concentration.PermutationLaw
import SomeBounds.Interfaces.SymmetrizableAssignment

/-!
# Variance for a countable class under uniform permutation sampling

The same constant works for every finite prefix and the full countable class.
The extended variance avoids any integrability convention for the supremum.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal
noncomputable section
namespace SomeBounds.PermutationSymmetrization
open IndependentProcesses

variable {R K Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
  [MeasurableSpace R] [Fintype K] [Nonempty K] {n : ℕ}

theorem variance_permuted_empirical [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (hn : 0 < n) (P : Fin n → Measure R)
    [∀ i, IsProbabilityMeasure (P i)] (ν : Measure (Equiv.Perm (Fin n))) [IsProbabilityMeasure ν]
    (hν : FlatLaw ν) (W : Ω → Fin n → R) (π : Ω → Equiv.Perm (Fin n))
    (hlaw : MeasurePreserving (fun ω => (W ω, π ω)) Pr ((Measure.pi P).prod ν))
    (A : K → ℕ → Fin n → Fin n → R → ℝ) (c : K → ℕ → Fin n → ℝ)
    (hm : ∀ k j i r, Measurable (A k j i r))
    (hi : ∀ k j i, Integrable (fun ω => A k j i (π ω i) (W ω i)) Pr) :
    evariance (fun ω => ⨆ p : K × ℕ, Pn fun i => A p.1 p.2 i (π ω i) (W ω i)
        - ∫ z, A p.1 p.2 i (π z i) (W z i) ∂Pr) Pr ≤
      ∫⁻ ω, ⨆ m : ℕ, ENNReal.ofReal (12 / n * ⨆ q : K × Fin (m + 1),
        Pn fun i => (A q.1 q.2 i (π ω i) (W ω i) - c q.1 q.2 i)^2) ∂Pr := by
  let X (k : K) (j : ℕ) (i : Fin n) (ω : Ω) := A k j i (π ω i) (W ω i)
  have hX (k : K) (j : ℕ) (i : Fin n) : Measurable (X k j i) := by
    have hh : Measurable (fun x : (Fin n → R) × Equiv.Perm (Fin n) => A k j i (x.2 i) (x.1 i)) :=
      measurable_from_prod_countable_left fun σ => (hm k j i (σ i)).comp (measurable_pi_apply i)
    exact hh.comp hlaw.measurable
  let Q (m : ℕ) (ω : Ω) := ⨆ q : K × Fin (m + 1),
    Pn fun i => (X q.1 q.2 i ω - c q.1 q.2 i)^2
  let v : ℝ := 12 / n
  have vp : 0 < v := by unfold v; positivity
  let B (ω : Ω) := ⨆ m : ℕ, ENNReal.ofReal (v * Q m ω)
  by_cases hf : (∫⁻ ω, B ω ∂Pr) = ⊤
  · exact le_top.trans_eq hf.symm
  have env := variance_envelope Pr X hX hi c vp hf
  rw [← ofReal_variance env.2.1]
  refine le_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp env.2.2) fun m => ?_
  have q0 (ω : Ω) : 0 ≤ Q m ω := iSup_Pn_nonneg _ (fun _ _ => sq_nonneg _)
  have mq : Measurable (Q m) := measurable_supPn fun q i =>
    ((hX q.1 q.2 i).sub measurable_const).pow_const 2
  have bnd : (∫⁻ ω, ENNReal.ofReal (v * Q m ω) ∂Pr) ≤ ∫⁻ ω, B ω ∂Pr :=
    lintegral_mono fun ω => le_iSup (fun l => ENNReal.ofReal (v * Q l ω)) m
  have iqv : Integrable (fun ω => v * Q m ω) Pr := by
    have h := integrable_toReal_of_lintegral_ne_top
      (ENNReal.measurable_ofReal.comp (measurable_const.mul mq)).aemeasurable
      (ne_top_of_le_ne_top hf bnd)
    refine h.congr (Eventually.of_forall fun ω => ?_)
    exact ENNReal.toReal_ofReal (mul_nonneg vp.le (q0 ω))
  have iq : Integrable (Q m) Pr := by
    simpa only [← mul_assoc, inv_mul_cancel₀ vp.ne', one_mul] using iqv.const_mul v⁻¹
  let e (k : K) (j : ℕ) (i : Fin n) := ∫ z, X k j i z ∂Pr
  let D (q : K × Fin (m + 1)) (i r : Fin n) (x : R) := A q.1 q.2 i r x - e q.1 q.2 i
  let d (q : K × Fin (m + 1)) (i : Fin n) := c q.1 q.2 i - e q.1 q.2 i
  have eq : (fun ω => ⨆ q, Pn fun i => (D q i (π ω i) (W ω i) - d q i)^2) = Q m := by
    simp only [D, d, sub_sub_sub_cancel_right, Q, X]
  have iv := variance_permuted_finite hn P ν hν W π hlaw D d
    (fun q i r => (hm q.1 q.2 i r).sub measurable_const) (eq.symm ▸ iq)
  rw [eq] at iv
  refine (ENNReal.ofReal_le_ofReal iv).trans (le_trans ?_ bnd)
  rw [← ofReal_integral_eq_lintegral_ofReal iqv
    (Eventually.of_forall fun ω => mul_nonneg vp.le (q0 ω)), integral_const_mul]

end SomeBounds.PermutationSymmetrization
