import SomeBounds.Decoupling.TableTransfer.GBalls

/-!
# Two successive covers, the second taken after translation
-/

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Contraction
open GaussianMeasure GaussianLipConcen


def near {T Ω : Type*} (V : T → Set Ω) (y : T) := {t : T // (V t ∩ V y).Nonempty}

variable {T I J : Type*} [Fintype I] [Fintype J]
    (V : T → Set (I → ℝ)) (W : ∀ y, near V y → Set (J → ℝ))

def cell (y : T) (j : near V y) (x : T) : Prop :=
  ∃ h : (V x ∩ V y).Nonempty, (W y ⟨x,h⟩ ∩ W y j).Nonempty

omit [Fintype I] in
lemma grid_size (a : Finset T) (b : ∀ y, Finset (near V y)) {Q r : ℝ}
    (ha : (a.card : ℝ) ≤ 2*Real.exp (Q/2))
    (hb : ∀ y, ((b y).card : ℝ) ≤ 2*Real.exp (Q/2))
    (hr : Q+2 ≤ r^2) :
    ((a.sigma b).card : ℝ) ≤ Real.exp (r^2) := by
  rw [Finset.card_sigma,Nat.cast_sum]
  have h := sum_le_sum (s := a) fun y _ => hb y
  rw [sum_const,nsmul_eq_mul] at h
  refine (h.trans (mul_le_mul_of_nonneg_right ha (by positivity))).trans ?_
  have he : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have hh := mul_le_mul_of_nonneg_right he (Real.exp_pos (Q/2)).le
  refine (mul_self_le_mul_self (by positivity) hh).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith

theorem grid {Q r : ℝ} (hr : Q+2 ≤ r^2)
    (ha : ∀ t, MeasurableSet (V t)) (hp : ∀ t, Fits I Q (V t))
    (hb : ∀ y j, MeasurableSet (W y j)) (hq : ∀ y j, Fits J Q (W y j)) :
    ∃ c : Finset (Σ y, near V y), (c.card : ℝ) ≤ Real.exp (r^2) ∧
      ∀ x, ∃ i ∈ c, cell V W i.1 i.2 x := by
  obtain ⟨a,ha',hc⟩ := cloud_cover V ha hp
  choose b hb' hd using fun y => cloud_cover (W y) (hb y) (hq y)
  refine ⟨a.sigma b,grid_size V a b ha' hb' hr,fun x => ?_⟩
  obtain ⟨y,hy,hxy⟩ := hc x
  obtain ⟨j,hj,he⟩ := hd y ⟨x,hxy⟩
  exact ⟨⟨y,j⟩,mem_sigma.mpr ⟨hy,hj⟩,hxy,he⟩

end SomeBounds.Decoupling.Contraction
end
