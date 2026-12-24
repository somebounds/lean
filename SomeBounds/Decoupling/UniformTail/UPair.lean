import SomeBounds.Decoupling.UniformTail.UAvg

/-!
# Pairing choices of blocks with their complements
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {m b k d r : ℕ} {D : Fin m → Type*} [∀ j, Fintype (D j)]
    {q u β : ℝ}

def flip (a : Fin m → Bool) : Fin m → Bool := fun i => !(a i)

def pairCount (D : Fin m → Type*) [∀ j, Fintype (D j)] (b : ℕ) (a : Fin m → Bool) : ℕ :=
  if (used D a).card ≤ b then 2 else 1

lemma used_flip (a : Fin m → Bool) : (used D a).card + (used D (flip a)).card =
    ∑ j, Fintype.card (D j) := by
  have he : used D (flip a) = (used D a)ᶜ := by
    ext x
    simp [used,flip]
  rw [he,card_add_card_compl,Fintype.card_sigma]

lemma pair_fit (D : Fin m → Type*) [∀ j, Fintype (D j)] (b : ℕ) :
    Copies D b (pairCount D b) := by
  intro a _
  unfold pairCount
  split <;> constructor <;> omega

lemma pair_price (hd : ∑ j, Fintype.card (D j) ≤ 2*b) (a : Fin m → Bool) :
    (1:ℝ)/pairCount D b a + 1/pairCount D b (flip a) ≤ 3/2 := by
  have he := used_flip (D := D) a
  unfold pairCount
  split_ifs <;> norm_num
  omega

theorem pair_total (hd : ∑ j, Fintype.card (D j) ≤ 2*b) :
    (∑ a ∈ rest m, (1:ℝ)/pairCount D b a) ≤ 3*2^m/4 - 1/2 := by
  let g := fun a => (1:ℝ) / pairCount D b a
  have hc : (∑ a, g (flip a)) = ∑ a, g a :=
    Equiv.sum_comp (⟨flip,flip,fun a => by ext; simp [flip],fun a => by ext; simp [flip]⟩ :
      Equiv.Perm (Fin m → Bool)) g
  have hs : (∑ a, (g a + g (flip a))) ≤ ∑ _a : Fin m → Bool, (3:ℝ)/2 :=
    sum_le_sum fun a _ => pair_price hd a
  have h₀ : g (fun _ => false) = 1/2 := by simp [g,pairCount,used]
  rw [sum_add_distrib,hc,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] at hs
  have he := add_sum_erase univ g (mem_univ (fun _ => false))
  rw [h₀] at he
  change (∑ a ∈ rest m, g a) ≤ _
  unfold rest
  linarith

end SomeBounds.Decoupling.UniformTail
end
