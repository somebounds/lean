import SomeBounds.Decoupling.TableTransfer.ProjMax

/-!
# A fixed tensor estimate implies the one-row bound
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.FixedRow
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections RowWidth

variable {D L C : Type*} [Fintype D] [Fintype L] [Fintype C]
  (P : Marginals D L C) (h : ArraySpace D L C ℝ) (z : D → L × C)
  {F B I : Finset D} (J : Finpartition F) {d : D}

def gain (K : ℝ) := K * (32*K+1)

variable {p K : ℝ}

lemma gain_ge (hk : 1 ≤ K) : 1 ≤ gain K :=
  one_le_mul_of_one_le_of_one_le hk (by linarith)

lemma by_samples (p : ℝ) (d : D) :
    costOf J p * symMean (P.row d) (sectionNorm P z J) h =
      av (P.row (E := ℝ) d) (originalAt P h z J p d) := by
  unfold originalAt
  rw [av_mul,av_expect _ (fun e x => sectionNorm P z J (withSigns (P.row d) h e x))]
  rfl

theorem bounded_of_fixed (hp : 2 ≤ p) (hk : 1 ≤ K) (he : Fixed P p K) :
    BoundedSigns P p (gain K) := by
  intro hn I J hj d hd g y b hb hu hc
  let : Nonempty C := ⟨(y d).2⟩
  let r := P.row (E := ℝ) d
  choose a W hw hm using he hn I ⟨J,hj⟩ d hd g y
  let v := trial P g y p d a
  have hp₀ : 0 < p := by linarith
  have hk₀ := zero_le_one.trans hk
  have hv : av r (levelAt v id) ≤ (32*K+1)*b := by
    apply absorb r v id hb hk₀ hp₀
    · exact fun t => population P g y hp hd hu (a t)
    · exact fun i c t => radius P g y hp hc i c (a t)
    · exact fun x => (family_le P g y a (hw x)).trans (hm x)
  have hg (x) : originalAt P g y J p d x ≤ K * levelAt v id x := by
    refine le_of_mul_le_mul_left ?_ (Real.sqrt_pos.mpr hp₀)
    rw [← mul_assoc,mul_comm (√p) K]
    exact (original_le P g y J hp hd (hw x)).trans (hm x)
  have ha := av_mono r hg
  rw [av_mul] at ha
  rw [by_samples,gain,mul_assoc]
  exact ha.trans (mul_le_mul_of_nonneg_left hv hk₀)

end SomeBounds.Decoupling.FixedRow
end
