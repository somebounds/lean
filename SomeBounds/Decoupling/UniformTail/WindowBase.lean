import SomeBounds.Decoupling.Rectangular
import Mathlib.MeasureTheory.Measure.Real

/-!
# A block excluded from the interval

The contribution from the empty choice depends only on the initial
observations. It can be intersected with the event for the rectangle
before using the union bound. All probabilities below are outer measures.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.StrictWindow
open Rectangular

variable {m : ℕ} {S E H : Type*} [MeasurableSpace S] [NormedAddCommGroup E]
    {D : Fin m → Type*} [∀ j, Fintype (D j)] (ν : Measure S) [IsProbabilityMeasure ν]
    (h : H → (Fin m → S) → E) (t : ℝ)

def hit (k : ℕ) : Set (Fin k → S) :=
  {x | ENNReal.ofReal t ≤ ⨆ l, ENNReal.ofReal ‖sumOn k (h l) x‖}

def box (D : Fin m → Type*) [∀ j, Fintype (D j)] : Set ((Σ j, D j) → S) :=
  {y | ENNReal.ofReal (2^m * t / m.factorial) ≤ ⨆ l, ENNReal.ofReal ‖unsigned D (h l) y‖}

def prob (k : ℕ) := (law (Fin k) ν).real (hit h t k)

def rect (D : Fin m → Type*) [∀ j, Fintype (D j)] :=
  (law (Σ j, D j) ν).real (box h t D)

omit [IsProbabilityMeasure ν] in
lemma prob_nn (k : ℕ) : 0 ≤ prob ν h t k := measureReal_nonneg

omit [IsProbabilityMeasure ν] in
lemma rect_nn : 0 ≤ rect ν h t D := measureReal_nonneg

def chosen (D : Fin m → Type*) [∀ j, Fintype (D j)] (b : ℕ) (a : Fin m → Bool) :=
  block (tag b D) (extend b (D := D) (fun _ _ => true)) a

def size (D : Fin m → Type*) [∀ j, Fintype (D j)] (b : ℕ) (a : Fin m → Bool) :=
  b + ∑ j ∈ univ.filter (fun j => a j = true), Fintype.card (D j)

def rest (m : ℕ) := (univ : Finset (Fin m → Bool)).erase (fun _ => false)

def onSet {I : Type*} [Fintype I] (A : Finset I) : Set (I → S) :=
  {x | ENNReal.ofReal t ≤ ⨆ l, ENNReal.ofReal ‖ordinary A (entries (h l) x)‖}

lemma select_law {I J : Type*} [Fintype I] [Fintype J] (u : J ↪ I) :
    MeasurePreserving (fun x : I → S => x ∘ u) (law I ν) (law J ν) := by
  have hi : iIndepFun (fun a : I => fun x : I → S => x a) (law I ν) :=
    iIndepFun_pi (μ := fun _ => ν) (X := fun _ => id) (fun _ => aemeasurable_id)
  refine ⟨Measurable.of_eval (fun j => measurable_pi_apply (u j)), ?_⟩
  have h' := (hi.precomp u.injective).map_fun_eq_pi_map
    (fun j => (measurable_pi_apply (u j)).aemeasurable)
  refine h'.trans (congrArg (fun Q : J → Measure S => Measure.pi Q) ?_)
  exact funext (fun j => (measurePreserving_eval (fun _ : I => ν) (u j)).map_eq)

lemma onSet_le {I : Type*} [Fintype I] (A : Finset I) :
    (law I ν).real (onSet h t A) ≤ prob ν h t A.card := by
  let u : Fin A.card ↪ I := A.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ A))
  unfold onSet prob Measure.real
  simp only [ordinary_extract]
  exact ENNReal.toReal_mono (measure_ne_top _ _) ((select_law ν u).measure_preimage_le (hit h t A.card))

omit [MeasurableSpace S] in
lemma rewrite_on {I : Type*} [Fintype I] (A : Finset I) (b : ℕ) (u : Fin b ↪ I)
    (hu : ∀ j, u j ∈ A) (he : ∀ l ∈ A, ∃ j, u j = l)
    (g : (Fin m → S) → E) (x : I → S) :
    ordinary A (entries g x) = sumOn b g (x ∘ u) := by
  unfold ordinary sumOn
  rw [← sum_filter]
  symm
  refine sum_bij (fun i _ => i.trans u)
    (fun i _ => mem_filter.mpr ⟨mem_univ _, fun _ => hu _⟩)
    (fun i _ k _ e => Function.Embedding.ext fun j => u.injective (congrArg (· j) e))
    ?_ (fun i _ => rfl)
  intro i hi
  choose f hf using fun j => he (i j) ((mem_filter.mp hi).2 j)
  have hu' : Function.Injective f := fun j k e =>
    i.injective ((hf j).symm.trans ((congrArg u e).trans (hf k)))
  exact ⟨⟨f,hu'⟩,mem_univ _,Function.Embedding.ext hf⟩

omit [MeasurableSpace S] in
lemma empty_eq (b : ℕ) (g : (Fin m → S) → E) (x : Labels b D → S) :
    ordinary (chosen D b (fun _ => false)) (entries g x) = sumOn b g (x ∘ Sum.inl) := by
  let u : Fin b ↪ Labels b D := ⟨Sum.inl,Sum.inl_injective⟩
  have he (l : Labels b D) (hl : l ∈ chosen D b (fun _ => false)) : ∃ j, u j = l := by
    rcases l with a | ⟨j,d⟩
    · exact ⟨a,rfl⟩
    · exact Bool.noConfusion ((mem_filter.mp hl).2 j rfl)
  exact rewrite_on _ b u (fun _ => mem_filter.mpr ⟨mem_univ _,fun _ h' => by cases h'⟩) he g x

def combine (b : ℕ) (D : Fin m → Type*) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Labels b D => S)).symm

lemma combine_law (b : ℕ) :
    MeasurePreserving (combine (S := S) b D) ((law (Fin b) ν).prod (law (Σ j, D j) ν))
      (law (Labels b D) ν) := measurePreserving_sumPiEquivProdPi_symm (fun _ => ν)

lemma other_le (b : ℕ) (a : Fin m → Bool) :
    ((law (Fin b) ν).prod (law (Σ j, D j) ν)).real
      (combine b D ⁻¹' onSet h t (chosen D b a)) ≤ prob ν h t (size D b a) := by
  have hc : (chosen D b a).card = size D b a := selected_size b a
  rw [← hc]
  exact (ENNReal.toReal_mono (measure_ne_top _ _)
    ((combine_law (D := D) ν b).measure_preimage_le (onSet h t (chosen D b a)))).trans
    (onSet_le ν h t _)

end SomeBounds.Decoupling.StrictWindow
end
