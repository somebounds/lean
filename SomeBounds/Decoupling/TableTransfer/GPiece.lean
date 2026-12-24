import SomeBounds.Decoupling.TableTransfer.GBranch

/-!
# A common Lipschitz bound on a cell and its finite maximum
-/

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Contraction
open GaussianMeasure GaussianLipConcen


variable {T : Type*} [Fintype T] {n : ℕ} {d z : ℝ}
    {v : T → Point n → ℝ} {P : T → Prop} {child : ℝ → Prop}

lemma lipschitz_sandwich {a b : Point n → ℝ} (ha : LipschitzWith d.toNNReal a) (hb : LipschitzWith d.toNNReal b)
    (x y : Point n) (hx : b x ≤ a x) (hy : a y ≤ b y) :
    dist (a x) (b y) ≤ (d.toNNReal : ℝ) * dist x y := by
  have h := lipschitzWith_iff_dist_le_mul.mp ha x y
  have k := lipschitzWith_iff_dist_le_mul.mp hb x y
  rw [Real.dist_eq] at h k ⊢
  rw [abs_le]
  constructor
  · linarith only [hx, (abs_le.mp k).1]
  · linarith only [hy, (abs_le.mp h).2]

/-- Each translated test is bounded by a residual process and a common error.
Only the mean of the lower-order error has to be bounded here. -/
def Translates (v : T → Point n → ℝ) (P : T → Prop) (z : ℝ) (child : ℝ → Prop) :=
  ∃ a e : Point n → ℝ, Integrable a (stdGaussianE n) ∧ Integrable e (stdGaussianE n) ∧
    child (avg a) ∧ avg e ≤ z ∧ ∀ t, P t → ∀ x, v t x ≤ a x + e x

lemma one_piece (hd : 0 < d) (hp : ∃ t, P t)
    (hl : ∀ t, LipschitzWith d.toNNReal (v t)) (ht : Translates v P z child) :
    ∃ g : Point n → ℝ, LipschitzWith d.toNNReal g ∧ (∀ t, P t → ∀ x, v t x ≤ g x) ∧
      ∃ u, child u ∧ avg g ≤ u+z := by
  let s := univ.filter P
  obtain ⟨t,ht'⟩ := hp
  have hs : s.Nonempty := ⟨t,mem_filter.mpr ⟨mem_univ _,ht'⟩⟩
  choose i hi hm using fun x => exists_max_image s (fun t => v t x) hs
  let g (x) := v (i x) x
  have hg : LipschitzWith d.toNNReal g := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    exact lipschitz_sandwich (hl (i x)) (hl (i y)) x y (hm x _ (hi y)) (hm y _ (hi x))
  refine ⟨g,hg,fun t ht x => hm x _ (mem_filter.mpr ⟨mem_univ _,ht⟩),?_⟩
  obtain ⟨a,e,ha,he,hc,he',hv⟩ := ht
  refine ⟨avg a,hc,?_⟩
  have hle := integral_mono (lipschitzE_integrable hd.le hg) (ha.add he)
    (fun x => hv _ (mem_filter.mp (hi x)).2 x)
  simp only [Pi.add_apply] at hle
  rw [integral_add ha he] at hle
  exact hle.trans (add_le_add le_rfl he')

end SomeBounds.Decoupling.Contraction
end
