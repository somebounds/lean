import SomeBounds.Decoupling.TableTransfer.TBase

/-!
# A dimension-free Gaussian contraction estimate by induction on the support
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.TableTensor
open GaussianMeasure GaussianLipConcen Contraction

variable {D T : Type*} [Fintype T] {n : ℕ} {F g i : Finset D} {S J : Finset (Finset D)}
  (c : Finset D → T → Fin n) (w : T → ℝ) {q M U H s W : ℝ}
variable [Fintype D] {C : ℝ} {R : ℕ → ℝ → ℝ → Prop}

theorem by_slots (hcod : Coding c) (hn : 0 < n) (hq : 1 ≤ q) (j : ℕ)
    (hf : F.card ≤ j+2) (hm : 0 < M) (hb : Bounded c w F q M)
    (a : Axis F) :
    width c w a.S a.g q ≤ levels (Fintype.card (Finset D)) j * M := by
  let d := Fintype.card (Finset D)
  have hp := zero_lt_one.trans_le hq
  induction j generalizing F w M with
  | zero =>
    have ha := block_count a.valid
    rw [card_insert_of_notMem a.apart] at ha
    rw [levels,one_mul]
    exact two c w hcod hp hb a (by omega)
  | succ j ih =>
    have he : Earlier (realized c q) F.card (levels d j) := by
      rintro i hi b v hpos ⟨B,u,r,hh,hb',rfl⟩
      exact ih u (by omega) hpos hb' r
    let f (b : Axis F) := width c w b.S b.g q
    obtain ⟨b,_,hmax⟩ := exists_max_image univ f ⟨a,mem_univ _⟩
    apply le_trans (hmax a (mem_univ _))
    by_cases h : b.S.card ≤ 1
    · exact (two c w hcod hp hb b h).trans
        (le_mul_of_one_le_left hm.le (levels_one _ _))
    have hstep := step c w hcod hn hq hm hb b (by omega) (levels_one d j) he
      (fun r => hmax r (mem_univ _))
    rw [levels]
    exact hstep.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hm.le)

def constant (d : ℕ) := levels (2^d) (d-2)

lemma constant_ge (d : ℕ) : 1 ≤ constant d := levels_one _ _

/-- One common bound on all weighted partition norms controls every
Gaussian contraction. The dimension, number of rows, coding and weights
do not occur in the constant. -/
theorem gaussian (hcod : Coding c) (hq : 1 ≤ q) (hm : 0 ≤ M)
    (hb : Bounded c w F q M) (a : Axis F) :
    width c w a.S a.g q ≤ constant (Fintype.card D) * M := by
  have hp := zero_lt_one.trans_le hq
  by_cases hn : 0 < n
  · rcases hm.eq_or_lt with he|hpos
    · rw [← he,mul_zero]
      exact vanishes c w hp a hb he.ge
    have hf := card_le_univ F
    unfold constant
    rw [← Fintype.card_finset]
    exact by_slots c w hcod hn hq _ (by omega) hpos hb a
  have hem : IsEmpty T := ⟨fun t => hn (Fin.pos (c ∅ t))⟩
  have he : Bounded c w F q 0 := by
    intro E _
    have he' : op c w E ≤ 0 := op_le c w E fun _ _ => by simp [evalAt]
    exact mul_nonpos_of_nonneg_of_nonpos (pow_pos hp _).le he'
  exact (vanishes c w hp a he le_rfl).trans
    (mul_nonneg (zero_le_one.trans (constant_ge _)) hm)

end SomeBounds.Decoupling.TableTensor
end
