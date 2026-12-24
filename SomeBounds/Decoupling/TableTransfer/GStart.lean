import SomeBounds.Decoupling.TableTransfer.GSupport
import SomeBounds.Decoupling.TableTransfer.GLinear

/-!
# Start the refinement from a possibly infinite family of linear tests
-/

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Contraction
open GaussianMeasure GaussianLipConcen

variable {X : Type*} [AddCommGroup X] {n m : ℕ} {L q U : ℝ}
variable (A : Model X n L) {T : Type*} [Nonempty T] {x : T → X}
  {a d ε W M target : ℝ} {F : Point n → ℝ}

theorem finite_start (hl : 1 ≤ L) (hd : 0 < d)
    (h : Support A x a d F) (hw : 2*W ≤ L * avg F) :
    ∃ (m : ℕ) (r : Fin m → X) (g : Point n → ℝ),
      0 < m ∧ Region A r a d ∧ Maximum A r g ∧ W ≤ L*avg g := by
  have hL := zero_lt_one.trans_le hl
  by_cases hpos : 0 < W
  · let b := avg (fun z : Point n => ‖z‖)
    have hb : 0 ≤ b := integral_nonneg fun _ => norm_nonneg _
    let ε := W/(L*(b+1))
    have he : 0 < ε := by unfold ε; positivity
    obtain ⟨k,r,g,hk,hr,hg,hh⟩ := approximation A hd he h
    refine ⟨k,r,g,hk,hr,hg,?_⟩
    have h1 : L*(ε*(b+1)) = W := by
      have hp : 0 < b + 1 := by positivity
      unfold ε
      field_simp
    have h2 : L * avg F ≤ L * (avg g + ε*b) := mul_le_mul_of_nonneg_left hh hL.le
    linarith only [h1,h2,hw,mul_pos hL he]
  obtain ⟨k,r,g,hk,hr,hg,_⟩ := approximation A hd zero_lt_one h
  refine ⟨k,r,g,hk,hr,hg,(le_of_not_gt hpos).trans (mul_nonneg hL.le ?_)⟩
  let i : Fin k := ⟨0,hk⟩
  rw [← A.centered (r i)]
  exact integral_mono (A.int _) hg.1 (hg.2.2 i)

theorem support_profiles {X : Type} [AddCommGroup X] (B : Model X n L) {y : T → X}
    (hl : 1 ≤ L) (hq : 0 < q) (hm : 0 < M) (hw : 0 ≤ W) (ht : target ≤ W)
    (hp : ∀ s, 0 < s → s ≤ 1 → Noise B q (M+W) s)
    (h : Support B y M (M/q) F) (hstart : 2*W ≤ L * avg F) :
    Profiles L q M target := by
  obtain ⟨k,r,g,hk,hr,hg,hh⟩ := finite_start B hl (div_pos hm hq) h hstart
  exact ⟨X,inferInstance,n,k,B,r,g,W,hw,ht,hp,hk,hr,hg,hh⟩

end SomeBounds.Decoupling.Contraction
end
