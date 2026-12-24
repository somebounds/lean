import SomeBounds.Decoupling.TableTransfer.TTests

/-!
# Index the products in a partial Gaussian contraction by sets of coordinates
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.TableTensor
open GaussianMeasure GaussianLipConcen Contraction


variable {I : Type*} {n b : ℕ} (e : I × Fin n ≃ Fin b) (J : Finset I)

abbrev Column (J : Finset I) (n : ℕ) := ↥J → Fin n

def picks (a : Column J n) : Finset (Fin b) := univ.image (fun i : ↥J => e (i.val,a i))

lemma distinct (a : Column J n) : Function.Injective (fun i : ↥J => e (i.val,a i)) := by
  intro i j h
  exact Subtype.ext (congrArg Prod.fst (e.injective h))

lemma degree (a : Column J n) : (picks e J a).card = J.card := by
  rw [picks,card_image_of_injective _ (distinct e J a)]
  simp

lemma read_picks : Function.Injective (picks e J) := by
  intro a v h
  funext i
  have hi : e (i.val,a i) ∈ picks e J a :=
    mem_image.mpr ⟨i,mem_univ _,rfl⟩
  rw [h] at hi
  obtain ⟨j,_,hj⟩ := mem_image.mp hi
  have hp := e.injective hj
  have he : j = i := Subtype.ext (congrArg Prod.fst hp)
  subst j
  exact (congrArg Prod.snd hp).symm

def block (z : Fin b → ℝ) (i : I) : Point n :=
  WithLp.toLp 2 (fun a => z (e (i,a)))

variable {T : Type*} (c : I → T → Fin n)

def column (t : T) : Column J n := fun i => c i.val t

lemma picks_value (z : Fin b → ℝ) (t : T) :
    monoG (picks e J (column J c t)) z = kernel c J (block e z) t := by
  rw [mono_value,picks,prod_image (distinct e J _).injOn]
  unfold kernel
  conv_rhs => rw [← prod_attach]
  simp [column,block]

end SomeBounds.Decoupling.TableTensor
end
