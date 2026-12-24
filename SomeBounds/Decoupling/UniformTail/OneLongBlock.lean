import SomeBounds.Decoupling.UniformTail.SingletonBound
import SomeBounds.Decoupling.UniformTail.StrictBlocks

/-!
# Strict unsigned cutoff with one arbitrary block and singleton slots

Integrate first in the one long block. For any fixed values in the other
slots we may enlarge it to the first multiple above the cutoff. All the
nonzero terms in the expansion now belong to the required interval.
-/
noncomputable section
open MeasureTheory Finset
open scoped ENNReal Classical
namespace SomeBounds.Decoupling.Singletons
open Rectangular
variable {s : ℕ} {H S : Type*} [MeasurableSpace S] [Countable H]
  {h : H → (Fin (s+1) → S) → ℝ} (ν : Measure S) [IsProbabilityMeasure ν]

def event (h : H → (Fin (s+1) → S) → ℝ) (d : ℕ) (u : ℝ) :=
  {p : (Fin d → S) × (Fin s → S) |
    ENNReal.ofReal u ≤ ⨆ l, ENNReal.ofReal |∑ i, h l (Fin.cons (p.1 i) p.2)|}

lemma measurable_event (hh : ∀ l, Measurable (h l)) (d : ℕ) (u : ℝ) :
    MeasurableSet (event h d u) := by
  apply measurableSet_le measurable_const
  apply Measurable.iSup
  intro l
  apply Measurable.ennreal_ofReal
  apply continuous_abs.measurable.comp
  apply Finset.measurable_fun_sum
  intro i _
  apply (hh l).comp
  apply Measurable.of_eval
  intro j
  cases j using Fin.cases with
  | zero => exact (measurable_pi_apply i).comp measurable_fst
  | succ j => simpa using
      (show Measurable (fun p : (Fin d → S) × (Fin s → S) => p.2 j) from
        (measurable_pi_apply j).comp measurable_snd)

lemma enlarge (hh : ∀ l, Measurable (h l)) (d r : ℕ) (hr : 0 < r) {u : ℝ} (hu : 0 < u) :
    ((law (Fin d) ν).prod (law (Fin s) ν)) (event h d (2*u)) ≤
      2 * ((law (Fin (r*d)) ν).prod (law (Fin s) ν)) (event h (r*d) u) := by
  rw [Measure.prod_apply_symm (measurable_event hh _ _),
    Measure.prod_apply_symm (measurable_event hh _ _),← lintegral_const_mul' _ _ (by simp)]
  apply lintegral_mono
  intro z
  let g (l : H) (x : S) := h l (Fin.cons x z)
  have hg (l : H) : Measurable (g l) := by
    apply (hh l).comp
    apply Measurable.of_eval
    intro i
    cases i using Fin.cases with
    | zero => exact measurable_id
    | succ j => simp
  have hh' := PairLabels.multiple ν (Fin d) r hr hg hu
  rw [Fintype.card_fin] at hh'
  exact hh'

omit [Countable H] in
lemma large_block (k : ℕ) (hs : ∀ l x (p : Equiv.Perm (Fin (s+1))), h l (x ∘ p) = h l x)
    (t : ℝ) {B : ℝ≥0∞}
    (hb : ∀ n, k ≤ n → n ≤ k+s →
      law (Fin n) ν {x | ENNReal.ofReal t ≤ ⨆ l, ENNReal.ofReal ‖sumOn n (h l) x‖} ≤ B) :
    ((law (Fin k) ν).prod (law (Fin s) ν)) (event h k (2^s * t / (s+1).factorial)) ≤
      2^s * B := by
  let m := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin s => S)).symm
  have hm : MeasurePreserving m ((law (Fin k) ν).prod (law (Fin s) ν))
      (law (Fin k ⊕ Fin s) ν) := measurePreserving_sumPiEquivProdPi_symm (fun _ => ν)
  have H' := at_length ν k hs t hb
  simp only [rectangle_eq,Real.norm_eq_abs] at H'
  refine le_trans ?_ H'
  exact hm.measure_preimage_le {x | ENNReal.ofReal (2^s * t / (s+1).factorial) ≤
    ⨆ l, ENNReal.ofReal |∑ i, h l (Fin.cons (x (Sum.inl i)) (fun j => x (Sum.inr j)))|}

theorem strict (hh : ∀ l, Measurable (h l))
    (hs : ∀ l x (p : Equiv.Perm (Fin (s+1))), h l (x ∘ p) = h l x)
    (b d : ℕ) (hd : 0 < d) {t : ℝ} (ht : 0 < t) {B : ℝ≥0∞}
    (hb : ∀ n, b < n → n ≤ b+d+s →
      law (Fin n) ν {x | ENNReal.ofReal t ≤ ⨆ l, ENNReal.ofReal ‖sumOn n (h l) x‖} ≤ B) :
    ((law (Fin d) ν).prod (law (Fin s) ν))
      (event h d (2^(s+1) * t / (s+1).factorial)) ≤ 2^(s+1) * B := by
  let r := b/d + 1
  have he := Nat.div_add_mod b d
  have hl := Nat.mod_lt b hd
  have h1 : b < r*d := by
    unfold r
    rw [Nat.add_mul,one_mul,Nat.mul_comm (b/d)]
    omega
  have h2 : r*d ≤ b+d := by
    unfold r
    rw [Nat.add_mul,one_mul,Nat.mul_comm (b/d)]
    omega
  have hr := large_block ν (r*d) hs t (B := B) (fun n hu hv => hb n (h1.trans_le hu) (by omega))
  have hp : 0 < (2:ℝ)^s * t / (s+1).factorial := by positivity
  have ha := enlarge ν hh d r (Nat.succ_pos _) hp
  rw [pow_succ',pow_succ',mul_assoc,mul_div_assoc,mul_assoc]
  exact ha.trans (mul_le_mul_right hr _)

end SomeBounds.Decoupling.Singletons
end
