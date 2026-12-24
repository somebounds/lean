import SomeBounds.Decoupling.TableTransfer.GGrid
import SomeBounds.Decoupling.TableTransfer.GPiece

/-!
# From translated neighborhoods to the one-step bound
-/

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Contraction
open GaussianMeasure GaussianLipConcen


lemma center_in {T I J : Type*} [Fintype J] (V : T → Set (I → ℝ))
    (W : ∀ y, near V y → Set (J → ℝ)) (y : T) (j : near V y) {Q : ℝ}
    (hc : Fits J Q (W y j)) : cell V W y j j.val := by
  have hh := cloud_mass hc
  have h : (W y j).Nonempty := by
    by_contra! he
    rw [he,measureReal_empty] at hh
    exact (show 0 < Real.exp (-Q/2) * (1/2) by positivity).not_ge hh
  obtain ⟨z,hz⟩ := h
  exact ⟨j.property,z,hz,hz⟩

def TwoCovers (w d r z : ℝ) (child : ℝ → Prop) : Prop :=
  ∃ (n m a b : ℕ) (Q : ℝ) (V : Fin m → Set (Fin a → ℝ))
    (W : ∀ y, near V y → Set (Fin b → ℝ)) (v : Fin m → Point n → ℝ) (f : Point n → ℝ),
    0 < n ∧ Q+2 ≤ r^2 ∧
    (∀ t, MeasurableSet (V t)) ∧ (∀ t, Fits (Fin a) Q (V t)) ∧
    (∀ y j, MeasurableSet (W y j)) ∧ (∀ y j, Fits (Fin b) Q (W y j)) ∧
    (∀ t, LipschitzWith d.toNNReal (v t)) ∧ Integrable f (stdGaussianE n) ∧ avg f = w ∧
    (∀ x, ∃ t, f x ≤ v t x) ∧
    ∀ y j, Translates v (cell V W y j) z child

theorem make_split {w d r z : ℝ} {child : ℝ → Prop}
    (hd : 0 < d) (h : TwoCovers w d r z child) : Split w d r z child := by
  obtain ⟨n,m,a,b,Q,V,W,v,f,hn,hr,ha,hp,hb,hq,hl,hi,hf,he,ht⟩ := h
  obtain ⟨c,hc,hx⟩ := grid V W hr ha hp hb hq
  let e : Fin c.card ≃ ↥c := c.equivFin.symm
  have piece (i : Fin c.card) := one_piece hd
    (show ∃ t, cell V W (e i).val.1 (e i).val.2 t from
      ⟨_,center_in V W _ _ (hq _ _)⟩) hl (ht _ _)
  choose g hg hle hu using piece
  refine ⟨n,hn,c.card,hc,f,g,hi,hf,fun x => ?_,hg,hu⟩
  obtain ⟨t,ht'⟩ := he x
  obtain ⟨i,hi',hcell⟩ := hx t
  refine ⟨e.symm ⟨i,hi'⟩,ht'.trans (hle _ t ?_ x)⟩
  rw [Equiv.apply_symm_apply]
  exact hcell

end SomeBounds.Decoupling.Contraction
end
