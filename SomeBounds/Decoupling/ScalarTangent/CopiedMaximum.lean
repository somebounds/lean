import SomeBounds.Decoupling.ScalarTangent.DoubleLevel
import SomeBounds.Decoupling.ScalarTangent.LossBound

/-!
# A maximal inequality for conditionally symmetric draws

All losses are nonnegative on the nonnegative half-line.
We work with extended expectations throughout, including when
finiteness of the original moment is still to be proved.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set unitInterval
open scoped ENNReal Classical
namespace SomeBounds.Decoupling.Travel
open SmallTail Tangent TangentGrowth

variable {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℕ m}
  {P : Measure Ω} {D : ℕ → Ω → ℝ} {F : ℕ → Ω → I → ℝ} {q : ℝ} {Φ : ℝ → ℝ}

def peak (D : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  (Finset.range (n+1)).sup' (by simp) fun i => |path D i ω|

lemma below_peak {i n : ℕ} (hi : i ≤ n) (D : ℕ → Ω → ℝ) (ω : Ω) :
    |path D i ω| ≤ peak D n ω :=
  Finset.le_sup' (fun i => |path D i ω|) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

lemma peak_nn (D : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : 0 ≤ peak D n ω :=
  (abs_nonneg _).trans (below_peak le_rfl D ω)

lemma peak_meas (hd : ∀ i, Measurable (D i)) (n : ℕ) : Measurable (peak D n) := by
  have hn : (Finset.range (n+1)).Nonempty := by simp
  have he : peak D n = (Finset.range (n+1)).sup' hn (fun i x => |path D i x|) := by
    funext ω
    exact (Finset.sup'_apply hn (fun i x => |path D i x|) ω).symm
  rw [he]
  exact Finset.measurable_sup' hn fun i _ =>
    (Finset.measurable_fun_sum (Finset.range i) (fun j _ => hd j)).abs

lemma peak_event (D : ℕ → Ω → ℝ) (n : ℕ) (L : ℝ) :
    {ω | L < peak D n ω} = event D L n := by
  ext ω
  simp only [Set.mem_ofPred_eq,peak,Finset.lt_sup'_iff,Finset.mem_range,Nat.lt_succ_iff,event]

def bound (q : ℝ) := 2*(2+2*exp (3*max 1 q))*11^q

theorem maximal [IsProbabilityMeasure P] (h : ∀ i, Draw P (ℱ i) (D i) (F i))
    (hd : ∀ i, Measurable[ℱ (i+1)] (D i))
    (hy : ∀ i ω, IdentDistrib (F i ω) (-F i ω) volume volume)
    (n : ℕ) (hq : 0 ≤ q) (mono : MonotoneOn Φ (Ici 0)) (zero : Φ 0 = 0)
    (growth : ∀ u, 0 ≤ u → Φ (11*u) ≤ (11:ℝ)^q * Φ u) :
    cost (P.prod uniforms) Φ (peak D n ∘ Prod.fst) ≤
      ENNReal.ofReal (bound q) * cost (P.prod uniforms) Φ (peak (copy F) n) := by
  have hm := peak_meas (fun i => (hd i).mono (ℱ.le _) le_rfl) n
  have hc (i) : Measurable (copy F i) := (draw_meas (h i)).mono ((enlarged ℱ).le _) le_rfl
  have he (L) : (P.prod uniforms).real {z | L < (peak D n ∘ Prod.fst) z} =
      P.real (event D L n) := by
    have ht : MeasurableSet {ω | L < peak D n ω} := measurableSet_lt measurable_const hm
    have eq := Measure.map_apply (μ := P.prod uniforms) measurable_fst ht
    rw [marginal,peak_event] at eq
    unfold Measure.real
    rw [eq,← peak_event]
    rfl
  refine TangentGrowth.integrated hq (fun z => peak_nn D n z.1) (peak_nn _ _)
    (hm.comp measurable_fst) (peak_meas hc n) ?_ mono zero growth
  intro L hL
  rw [he,he,peak_event]
  exact Travel.compare h hy hd hL (hq.trans (le_max_right _ _)) n

end SomeBounds.Decoupling.Travel
end
