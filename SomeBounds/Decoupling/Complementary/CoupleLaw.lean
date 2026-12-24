import SomeBounds.Decoupling.UniformTail.NearBinomial

/-!
# Measurable bounds on disjoint sets of labels
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Complementary
open Rectangular StrictWindow Packing BinomialTest

variable {I J V S H : Type*} [Fintype I] [Fintype J] [Fintype V]
    [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]

def append (u : J ↪ I) (v : V ↪ I) (hd : ∀ i j, u i ≠ v j) : J ⊕ V ↪ I where
  toFun := Sum.elim u v
  inj' := by
    rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (u.injective he)
    · exact False.elim (hd i j he)
    · exact False.elim (hd j i he.symm)
    · exact congrArg Sum.inr (v.injective he)

lemma cylinders (u : J ↪ I) (v : V ↪ I) (hd : ∀ i j, u i ≠ v j)
    (A : Set (J → S)) (B : Set (V → S)) (ha : MeasurableSet A) (hb : MeasurableSet B) :
    (law I ν).real ({x | x ∘ u ∈ A} ∩ {x | x ∘ v ∈ B}) =
      (law J ν).real A * (law V ν).real B := by
  let f := fun x : I → S => (x ∘ u,x ∘ v)
  have hf : MeasurePreserving f (law I ν) ((law J ν).prod (law V ν)) :=
    (measurePreserving_sumPiEquivProdPi (fun _ : J ⊕ V => ν)).comp
      (select_law ν (append u v hd))
  have hh := hf.measureReal_preimage (ha.prod hb).nullMeasurableSet
  simp only [Measure.real,Measure.prod_prod,ENNReal.toReal_mul] at hh
  exact hh

def listOf (Y : Finset I) : Fin Y.card ↪ I :=
  Y.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ Y))

variable {m : ℕ} (h : H → (Fin m → S) → ℝ) (t : ℝ)

def cover (Y : Finset I) : Set (I → S) :=
  {x | x ∘ listOf Y ∈ toMeasurable (law (Fin Y.card) ν) (hit h t Y.card)}

lemma cover_meas (Y : Finset I) : MeasurableSet (cover ν h t Y) :=
  (select_law ν (listOf Y)).measurable (measurableSet_toMeasurable _ _)

omit [IsProbabilityMeasure ν] in
lemma covered (Y : Finset I) : onSet h t Y ⊆ cover ν h t Y := by
  intro x hx
  apply subset_toMeasurable
  unfold onSet at hx
  simp only [ordinary_extract] at hx
  exact hx

lemma cover_prob (Y : Finset I) : (law I ν).real (cover ν h t Y) = prob ν h t Y.card := by
  refine ((select_law ν (listOf Y)).measureReal_preimage
    (measurableSet_toMeasurable _ (hit h t Y.card)).nullMeasurableSet).trans ?_
  rw [prob,Measure.real,Measure.real,measure_toMeasurable]

lemma cover_indep {Y Z : Finset I} (hd : Disjoint Y Z) :
    (law I ν).real (cover ν h t Y ∩ cover ν h t Z) =
      (law I ν).real (cover ν h t Y) * (law I ν).real (cover ν h t Z) := by
  have hs (i : Fin Y.card) (j : Fin Z.card) : listOf Y i ≠ listOf Z j := by
    intro he
    have hy : listOf Y i ∈ Y := (Y.equivFin.symm i).property
    rw [he] at hy
    exact disjoint_left.mp hd hy (Z.equivFin.symm j).property
  refine (cylinders ν _ _ hs _ _ (measurableSet_toMeasurable _ _)
    (measurableSet_toMeasurable _ _)).trans ?_
  rw [cover_prob,cover_prob,prob,prob]
  simp only [Measure.real,measure_toMeasurable]

end SomeBounds.Decoupling.Complementary
end
