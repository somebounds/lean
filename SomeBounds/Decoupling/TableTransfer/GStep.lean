import SomeBounds.Decoupling.TableTransfer.GInputs

/-!
# One induction step with an arbitrary choice of the largest Gaussian axis
-/

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Contraction
open GaussianMeasure GaussianLipConcen

variable {R : ℕ → ℝ → ℝ → Prop} {k : ℕ} {C M L q s W U H : ℝ}

/-- The original axis contributes target. W also controls all choices
of a different axis in the terms of the same order. -/
def Data (R : ℕ → ℝ → ℝ → Prop) (k : ℕ) (C L q M target : ℝ) :=
  ∃ (X T : Type) (_ : AddCommGroup X) (_ : Nonempty T)
      (n : ℕ) (unit : X → Prop) (V : X → Point n) (a : X → ℝ)
      (x : T → X) (F : Point n → ℝ) (W : ℝ),
    0 < n ∧ 0 ≤ W ∧ target ≤ W ∧ 2*W ≤ L * avg F ∧
    (∀ x, 0 ≤ a x) ∧ (∀ x y z, a (x-y) ≤ a (z-x) + a (z-y)) ∧
    (∀ i, unit (x i)) ∧ (∀ i j, unit (x i-x j)) ∧ (∀ i, a (x i) ≤ M) ∧
    (∀ i j, dist (V (x i)) (V (x j)) ≤ M/q) ∧ Integrable F (stdGaussianE n) ∧
    (∀ z b, (∀ i, form (V (x i)) z ≤ b) → F z ≤ b) ∧
    Mixed R k C L unit V a ∧
    ∀ s, 0 < s → s ≤ 1 → Substitution R k C L q (M+W) s unit V a

theorem step_profiles {target : ℝ} (hl : 1 ≤ L) (hc : 1 ≤ C)
    (hq : 0 < q) (hm : 0 < M) (hi : Earlier R k C)
    (h : Data R k C L q M target) : Profiles L q M target := by
  obtain ⟨X,T,inst,inst',n,unit,V,a,x,F,W,hn,hw,ht,hstart,
    ha,htri,hu,hv,hb,hd,hint,hF,hmix,hsub⟩ := h
  have moves := mixed_moves hc hi ha hmix
  let A := linearModel unit V a hn ha htri moves
  have hh : Support A x M (M/q) F :=
    ⟨hu,hv,hb,hd,⟨fun i => V (x i),fun _ _ => rfl⟩,hint,hF⟩
  refine support_profiles A hl hq hm hw ht ?_ hh hstart
  intro s hs hs'
  exact noise_of_substitution hc hi (add_pos_of_pos_of_nonneg hm hw)
    hq hs hs' (hsub s hs hs')

theorem step_bound {target : ℝ} (hl : 1 ≤ L) (hc : 1 ≤ C)
    (hq : 0 < q) (hm : 0 < M) (hi : Earlier R k C)
    (h : Data R k C L q M target) : target ≤ bound L * M :=
  of_local hl hq hm (profiles_local hl hq hm (step_profiles hl hc hq hm hi h))

end SomeBounds.Decoupling.Contraction
end
