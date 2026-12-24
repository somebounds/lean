import SomeBounds.Decoupling.StoppedMaxima

/-! A product of infinitely many pairs, with a common stopping rule.
The event that step j is taken uses only the first j−1 pairs. -/
noncomputable section
open MeasureTheory Set Finset
open scoped Classical ENNReal

namespace SomeBounds.Decoupling.StoppedMax

abbrev Sequence (E : Type*) := ℕ → E × E

variable {Ω E : Type*}

def limitAt (T : Ω → WithTop ℕ) (n : ℕ) (ω : Ω) := min n ((T ω).untopD n)

lemma reached (T : Ω → WithTop ℕ) (n j : ℕ) (ω : Ω) :
    j ≤ limitAt T n ω ↔ j ≤ n ∧ (j : WithTop ℕ) ≤ T ω := by
  unfold limitAt
  cases T ω <;> simp
  intro _
  rfl

def FromPast (T : Sequence E → WithTop ℕ) :=
  ∀ (j : ℕ) x y, (∀ k : ℕ, k+1 < j → x k = y k) →
    ((j : WithTop ℕ) ≤ T x ↔ (j : WithTop ℕ) ≤ T y)

def interchange (i : ℕ) (x : Sequence E) (k : ℕ) := if k < i then x k else (x k).swap

variable [NormedAddCommGroup E]

def pathSum (f : E × E → E) (i : ℕ) (x : Sequence E) := ∑ k ∈ range i, f (x k)

lemma preserve_prefix (f : E × E → E) (i j : ℕ) (h : j ≤ i) (x : Sequence E) :
    pathSum f j (interchange i x) = pathSum f j x := by
  refine sum_congr rfl fun k hk ↦ ?_
  simp only [interchange,ite_eq_left ((mem_range.mp hk).trans_le h)]

lemma swap_suffix (f g : E × E → E) (he : ∀ z, f z.swap = g z)
    (i j : ℕ) (h : i ≤ j) (x : Sequence E) :
    pathSum f j (interchange i x) - pathSum f i (interchange i x) =
      pathSum g j x - pathSum g i x := by
  unfold pathSum
  rw [← sum_Ico_eq_sub _ h,← sum_Ico_eq_sub _ h]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [interchange,ite_eq_right (not_lt.mpr (mem_Ico.mp hk).1),he]

variable [MeasurableSpace E]

def productLaw (P : ℕ → Measure E) : Measure (Sequence E) :=
  Measure.infinitePi fun i ↦ (P i).prod (P i)

variable (P : ℕ → Measure E) [∀ i, IsProbabilityMeasure (P i)]

instance : IsProbabilityMeasure (productLaw P) := by unfold productLaw; infer_instance

omit [NormedAddCommGroup E] in
lemma interchange_law (i : ℕ) :
    MeasurePreserving (interchange i) (productLaw P) (productLaw P) := by
  let f (k : ℕ) (z : E × E) := if k < i then z else z.swap
  have h (k) : MeasurePreserving (f k) ((P k).prod (P k)) ((P k).prod (P k)) := by
    by_cases he : k < i
    · simp only [f,ite_eq_left he]
      exact MeasurePreserving.id _
    · simp only [f,ite_eq_right he]
      exact Measure.measurePreserving_swap
  refine ⟨Measurable.of_eval fun k ↦ (h k).measurable.comp (measurable_pi_apply (X := fun _ : ℕ ↦ E × E) k),?_⟩
  exact (Measure.infinitePi_map_pi (fun k ↦ (P k).prod (P k)) (f := f)
    (fun k ↦ (h k).measurable)).trans (congrArg Measure.infinitePi (funext fun k ↦ (h k).map_eq))

variable [BorelSpace E] [SecondCountableTopology E]

lemma path_meas {f : E × E → E} (hf : Measurable f) (i : ℕ) :
    Measurable (pathSum f i) :=
  Finset.measurable_fun_sum _ fun k _ ↦ hf.comp (measurable_pi_apply k)

def cut_pair (T : Sequence E → WithTop ℕ) (hm : ∀ j : ℕ, MeasurableSet {x | (j : WithTop ℕ) ≤ T x})
    (hp : FromPast T) (n : ℕ) :
    Pair (productLaw P) (pathSum Prod.fst) (pathSum Prod.snd) (limitAt T n) where
  zero := fun x ↦ by simp [pathSum]
  zero' := fun x ↦ by simp [pathSum]
  active j := by
    by_cases h : j ≤ n
    · simpa only [reached,h,true_and] using hm j
    · simp [reached,h]
  meas j := (path_meas measurable_fst j).norm
  meas' j := (path_meas measurable_snd j).norm
  jump i := ((path_meas measurable_fst (i+1)).sub (path_meas measurable_fst i)).norm
  jump' i := ((path_meas measurable_snd (i+1)).sub (path_meas measurable_snd i)).norm
  swap := interchange
  law := interchange_law P
  before := preserve_prefix _
  before' := preserve_prefix _
  keep i j hj x := by
    rw [reached,reached]
    exact and_congr_right' (hp j _ _ (fun k hk ↦ ite_eq_left (show k < i by omega)))
  after := swap_suffix _ _ (fun _ ↦ rfl)
  after' := swap_suffix _ _ (fun _ ↦ rfl)

end SomeBounds.Decoupling.StoppedMax
end
