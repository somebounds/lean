import SomeBounds.Decoupling.TableTransfer.TStart
import SomeBounds.Decoupling.TableTransfer.TMixed
import SomeBounds.Decoupling.TableTransfer.TSub

/-!
# Absorb the maximum over all partitions and all Gaussian axes on this ground set
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.TableTensor
open GaussianMeasure GaussianLipConcen Contraction

variable {D T : Type*} [Fintype T] {n : ℕ} {F g i : Finset D} {S J : Finset (Finset D)}
  (c : Finset D → T → Fin n) (w : T → ℝ) {q M U H s W : ℝ}
variable [Fintype D] {C : ℝ} {R : ℕ → ℝ → ℝ → Prop}

theorem step (hcod : Coding c) (hn : 0 < n) (hq : 1 ≤ q) (hm : 0 < M)
    (hb : Bounded c w F q M) (a : Axis F) (hk : 2 ≤ a.S.card)
    (hc : 1 ≤ C) (hi : Earlier (realized c q) F.card C)
    (hmax : ∀ b : Axis F, width c w b.S b.g q ≤ width c w a.S a.g q) :
    width c w a.S a.g q ≤ bound (stepCost (Fintype.card (Finset D)) C) * M := by
  let : Nonempty (Axis F) := ⟨a⟩
  let L := stepCost (Fintype.card (Finset D)) C
  let V := vector c w a.S a.g q
  let W := width c w a.S a.g q
  have hl : 1 ≤ L := step_one _ hc
  have hp := zero_lt_one.trans_le hq
  have hw : 0 ≤ W := width_nn c w _ _ hp
  have ha := gauge_pos c w F hp
  have moves : Moves unit V (gauge c w F q) L :=
    mixed_moves hc hi ha (translated c w a hp hc hk)
  let B := linearModel unit V (gauge c w F q) hn ha (gauge_triangle c w hp) moves
  have hsup : Support B half M (M/q) (initial c w a q) :=
    ⟨half_unit,half_diff,fun x => gauge_bound c w hp hb (half_unit x),
      half_distance c w a hp hb,⟨fun x => V (half x),fun _ _ => rfl⟩,
      initial_int c w a q,initial_support c w a hp⟩
  obtain ⟨m,r,g,hcard,hr,hg,hh⟩ := finite_start B hl (div_pos hm hp) hsup
    (initial_mean c w a hp hc)
  apply of_local hl hp hm
  refine model_local B hl hp hm hw le_rfl ?_ hcard hr hg hh
  intro s hs hs'
  refine noise_of_substitution hc hi (add_pos_of_pos_of_nonneg hm hw) hp hs hs' ?_
  exact substitution c w hcod a hk hq hc hs hs'
    (fun b => (hmax b).trans (le_add_of_nonneg_left hm.le))
    (fun E h => (hb E h).trans (le_add_of_nonneg_right hw))

end SomeBounds.Decoupling.TableTensor
end
