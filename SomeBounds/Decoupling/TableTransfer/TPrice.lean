import SomeBounds.Decoupling.TableTransfer.TPart
import SomeBounds.Decoupling.TableTransfer.TSplit

/-!
# The grouped Euclidean block supplies the two deterministic prices
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.TableTensor
open GaussianMeasure GaussianLipConcen Contraction

variable {T I : Type*} [Fintype T] {n : ℕ}
    (c : I → T → Fin n) (w : T → ℝ) (S : Finset I)
variable (g : I) {q U M H s : ℝ}

variable {b : ℕ} (e : I × Fin n ≃ Fin b) (x : Inputs I n)

variable [DecidableEq I]

def coeffPart (q : ℝ) (J : Finset I) :=
  part c (weight c (q^S.card • w) (S \ J) x) J e g

def sameKey (J : Finset I) (h : I) :=
  ∀ t u, key c J g t = key c J g u ↔ c h t = c h u

lemma grouped_size {J : Finset I} {h : I} (hk : sameKey c g J h) (hq : 0 < q) :
    Contraction.frobenius (coeffPart c w S g e x q J).coeff =
      q^S.card * ‖co c w (S \ J) h x‖ := by
  rw [coeffPart,frob_part c _ J e g hk,← norm_co,co_scale_weight,norm_smul,
    Real.norm_eq_abs,abs_of_pos (pow_pos hq _)]

def Grouped (q U s : ℝ) :=
  ∀ J ∈ pieces S, ∃ h, sameKey c g J h ∧
    q^((S \ J).card+1)*‖co c w (S \ J) h x‖ ≤ if J = S then U else s*U

lemma price_part (hq : 0 < q) (hs : 2 ≤ S.card)
    (hc : Grouped c w S g x q U s) {J : Finset I} (hj : J ∈ pieces S) :
    Price (coeffPart c w S g e x q J) q U s := by
  obtain ⟨h,hk,hh⟩ := hc J hj
  obtain ⟨hne,hsub⟩ := mem_erase.mp hj
  have he : q * Contraction.frobenius (coeffPart c w S g e x q J).coeff ≤
      q^J.card * (if J = S then U else s*U) := by
    rw [grouped_size c w S g e x hk hq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ q^J.card))
    have ha : J.card + ((S \ J).card + 1) = S.card + 1 := by
      have ht := card_sdiff_add_card_eq_card (mem_powerset.mp hsub)
      omega
    rw [← mul_assoc,← mul_assoc,← pow_add,ha,pow_succ']
  by_cases hj' : J = S
  · right
    subst J
    simp only [ite_true] at he
    exact ⟨hs,he⟩
  left
  rw [ite_eq_right hj'] at he
  exact ⟨card_pos.mpr (nonempty_iff_ne_empty.mpr hne),he⟩

end SomeBounds.Decoupling.TableTensor
end
