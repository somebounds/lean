module

public import SomeBounds.Decoupling.BelowTwo

/-!
# Differences in each argument of a canonical array

For a fixed set of signs, switching the two entries in a pair changes
the sign of precisely the monomials that use that entry. Thus the
randomized sum of the differences is a short alternating sum of
ordinary sums. No centering or exponent restriction is needed for
this identity.
-/
open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.LargeTerms.LowSigns
open Rows Rows.Canonical SomeBounds.Decoupling.FiniteOrder

variable {J I K E : Type*} [Fintype J] [Fintype I] [MeasurableSpace E]
  {ν : J → I → Measure E} [∀ j i, IsProbabilityMeasure (ν j i)]
  {d : J → K → I} {H : K → (J → I → E) → ℝ} {a : Finset K} {p r L : ℝ}

abbrev paired (ν : J → I → Measure E) (j : J) (i : I) := (ν j i).prod (ν j i)

def join (x y : J → I → E) (j : J) (i : I) := (x j i, y j i)

lemma join_law :
    MeasurePreserving (fun z : (J → I → E) × (J → I → E) => join z.1 z.2)
      ((law ν).prod (law ν)) (law (paired ν)) := by
  let P := fun j => Measure.pi (ν j)
  have h (j : J) : MeasurePreserving
      (fun z : (I → E) × (I → E) => fun i => (z.1 i,z.2 i))
      ((P j).prod (P j)) (Measure.pi (paired ν j)) :=
    (measurePreserving_arrowProdEquivProdArrow E E I (ν j) (ν j)).symm
  exact (measurePreserving_pi _ _ h).comp
    (measurePreserving_arrowProdEquivProdArrow (I → E) (I → E) J P P).symm

def pick (b : J → Bool) (z : J → I → E × E) (j : J) (i : I) :=
  if b j then (z j i).1 else (z j i).2

lemma pick_law (b : J → Bool) :
    MeasurePreserving (pick b) (law (paired ν)) (law ν) := by
  have h (j : J) (i : I) : MeasurePreserving
      (fun z : E × E => if b j then z.1 else z.2) (paired ν j i) (ν j i) := by
    cases hj : b j
    · simpa using (measurePreserving_snd (μ := ν j i) (ν := ν j i))
    · simpa using (measurePreserving_fst (μ := ν j i) (ν := ν j i))
  exact measurePreserving_pi _ _ fun j => measurePreserving_pi _ _ (h j)

def delta (H : K → (J → I → E) → ℝ) (k : K) (z : J → I → E × E) :=
  ∑ b, sign b * H k (pick b z)

lemma delta_meas (h : Centered ν d p H) (k) : Measurable (delta H k) :=
  Finset.measurable_fun_sum univ fun b _ =>
    measurable_const.mul ((h.meas k).comp (pick_law (ν := ν) b).measurable)

lemma delta_lp (h : Centered ν d p H) (k) :
    MemLp (delta H k) (ENNReal.ofReal p) (law (paired ν)) :=
  memLp_finsetSum univ fun b _ =>
    ((h.lp k).comp_measurePreserving (pick_law b)).const_mul (sign b)

omit [∀ j i, IsProbabilityMeasure (ν j i)] in
lemma delta_uses (h : Centered ν d p H) (k) (x y : J → I → E × E)
    (he : ∀ j, x j (d j k) = y j (d j k)) : delta H k x = delta H k y :=
  sum_congr rfl fun b _ => congrArg (sign b * ·) (h.uses k _ _ fun j => by simp [pick,he])

lemma delta_array (h : Centered ν d p H) (hp : 0 < p) :
    Rows.Array (paired ν) d (p/2) (squares (delta H)) :=
  squared hp (delta_meas h) (delta_lp h) (delta_uses h)

def permute (c : J → Bool) : Equiv.Perm (J → Bool) where
  toFun b j := if c j then b j else !(b j)
  invFun b j := if c j then b j else !(b j)
  left_inv b := by funext j; cases h : c j <;> simp [h]
  right_inv b := by funext j; cases h : c j <;> simp [h]

lemma permute_sign (c b : J → Bool) : sign (permute c b) = sign c * sign b := by
  unfold sign
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by cases h : c j <;> cases e : b j <;> simp [permute,h,e,spin]

omit [∀ j i, IsProbabilityMeasure (ν j i)] in
lemma paint_pick (h : Centered ν d p H) (k : K) (e : J × I → Bool)
    (b : J → Bool) (x y : J → I → E) :
    H k (pick b (join x y)) = H k (paint e (permute (colors d e k) b) x y) := by
  apply h.uses
  intro j
  cases h1 : e (j,d j k) <;> cases h2 : b j <;> simp [pick,join,paint,permute,colors,h1,h2]

omit [∀ j i, IsProbabilityMeasure (ν j i)] in
lemma signed_delta (h : Centered ν d p H) (a : Finset K) (e : J × I → Bool)
    (x y : J → I → E) :
    row a (signed d e (delta H)) (join x y) =
      ∑ b, sign b * row a H (paint e b x y) := by
  simp only [row,signed,delta,mul_sum]
  rw [sum_comm (s := (univ : Finset (J → Bool))) (t := a)]
  refine sum_congr rfl fun k _ => ?_
  refine Fintype.sum_equiv (permute (colors d e k)) _ _ fun b => ?_
  rw [permute_sign,paint_pick h,mul_assoc]

end SomeBounds.Decoupling.LargeTerms.LowSigns
end
