import SomeBounds.Decoupling.TableTransfer.TNoise

/-!
# Substitute scaled Gaussian inputs in the multilinear process
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.TableTensor
open GaussianMeasure GaussianLipConcen Contraction

variable {D T : Type*} [Fintype T] {n : ℕ} {F g i : Finset D} {S J : Finset (Finset D)}
  (c : Finset D → T → Fin n) (w : T → ℝ) {q M U H s W : ℝ}
variable [Fintype D] {C : ℝ} {R : ℕ → ℝ → ℝ → Prop}

theorem substitution (hcod : Coding c) (a : Axis F) (hk : 2 ≤ a.S.card)
    (hq : 1 ≤ q) (hc : 1 ≤ C) (hs : 0 < s) (hs' : s ≤ 1)
    (hu : ∀ b : Axis F, width c w b.S b.g q ≤ U) (hb : Bounded c w F q U) :
    Substitution R F.card C (stepCost (Fintype.card (Finset D)) C) q U s
      unit (vector c w a.S a.g q) (gauge c w F q) := by
  let : Nonempty (Axis F) := ⟨a⟩
  let d := Fintype.card (Finset D)
  let H := noiseCost d C
  have hh : 1 ≤ H := noise_one _ hc
  have hp := zero_lt_one.trans_le hq
  let e := Fintype.equivFin (Finset D × Fin n)
  let P := fun z => (s/(H*q)) • block e z
  have hm : Measurable P := (block_meas e).const_smul (s/(H*q))
  refine ⟨_,H,d*(H*q/s)^2,P,shiftInput e (H*q/s),hh,
    translate_cost d hq hh hs hs',fun x hx => shift_cost e _ hx,
    fun x _ => shift_value e hp (zero_lt_one.trans_le hh) hs x,?_,?_,?_,
    noise_terms c w e hp hc hs hu,?_⟩
  · exact fun x => (gauge_meas c w F q).comp (hm.sub measurable_const)
  · exact fun x => measurable_const.dist ((co_cont c _ a.S a.g).measurable.comp hm)
  · intro z
    unfold P
    rw [block_neg,gauge_neg]
  exact fun x hx ha => expand_table c w _ _ e x hp hs hh (noise_ge d hc) hk
    (grouped c w hcod hp a hb hx ha)

end SomeBounds.Decoupling.TableTensor
end
