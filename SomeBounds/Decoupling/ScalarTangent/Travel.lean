import SomeBounds.Decoupling.ScalarTangent.IndependentTilt

/-!
# Displacement between two crossings

At time i use the next increment exactly when the path has
crossed the first level but has yet to cross the second.
Until the second crossing, the difference between the path and
the selected sum is at most three times the first level.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped Classical
namespace SomeBounds.Decoupling.Travel
open SmallTail

variable {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℕ m}
  {D : ℕ → Ω → ℝ} {L : ℝ} {n : ℕ} {ω : Ω}

def active (D : ℕ → Ω → ℝ) (L : ℝ) (i : ℕ) :=
  event D L i \ event D (10*L) i

def selected (D : ℕ → Ω → ℝ) (L : ℝ) (i : ℕ) (ω : Ω) :=
  if ω ∈ active D L i then clip L (D i ω) else 0

def jump (D : ℕ → Ω → ℝ) (L : ℝ) (n : ℕ) :=
  {ω | ∃ i < n, 2 * L < |D i ω|}

lemma event_inc {k : ℕ} (hk : k ≤ n) (h : ω ∈ event D L k) : ω ∈ event D L n := by
  obtain ⟨i,hi,hu⟩ := h
  exact ⟨i,hi.trans hk,hu⟩

lemma event_next (D : ℕ → Ω → ℝ) (L : ℝ) (n : ℕ) :
    event D L (n+1) = event D L n ∪ {ω | L < |path D (n+1) ω|} := by
  ext ω
  constructor
  · rintro ⟨i,hi,hu⟩
    rcases hi.eq_or_lt with h|h
    · subst i
      exact Or.inr hu
    exact Or.inl ⟨i,Nat.le_of_lt_succ h,hu⟩
  rintro (h|h)
  · exact event_inc (Nat.le_succ _) h
  exact ⟨_,le_rfl,h⟩

lemma event_known (hm : ∀ i, Measurable[ℱ (i+1)] (D i)) (L : ℝ) (n : ℕ) :
    MeasurableSet[ℱ n] (event D L n) := by
  have last (i) : MeasurableSet[ℱ i] {ω | L < |path D i ω|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (path_adapt hm i))
  induction n with
  | zero =>
    have he : event D L 0 = {ω | L < |path D 0 ω|} := by ext; simp [event]
    exact he.symm ▸ last 0
  | succ n ih =>
    rw [event_next]
    exact (ℱ.mono (Nat.le_succ n) _ ih).union (last _)

lemma known (hm : ∀ i, Measurable[ℱ (i+1)] (D i)) (L : ℝ) (i : ℕ) :
    MeasurableSet[ℱ i] (active D L i) :=
  (event_known hm _ _).diff (event_known hm _ _)

lemma selected_meas (hm : ∀ i, Measurable[ℱ (i+1)] (D i)) (L : ℝ) (i : ℕ) :
    Measurable[ℱ (i+1)] (selected D L i) :=
  Measurable.ite (ℱ.mono (Nat.le_succ i) _ (known hm L i))
    ((clip_meas L).comp (hm i)) measurable_const

lemma off (ho : ω ∉ event D L n) : path (selected D L) n ω = 0 := by
  refine Finset.sum_eq_zero fun i hi => ?_
  have hn : ω ∉ active D L i :=
    fun ha => ho (event_inc (Finset.mem_range.mp hi).le ha.1)
  exact ite_eq_right hn

lemma before (hL : 0 ≤ L) (hj : ω ∉ jump D L (n+1)) (hh : ω ∉ event D (10*L) n) :
    |path D (n+1) ω - path (selected D L) (n+1) ω| ≤ 3 * L := by
  induction n with
  | zero =>
    have hn : ω ∉ event D L 0 := by simp [event,path,not_lt.mpr hL]
    have hu : |D 0 ω| ≤ 2*L := le_of_not_gt fun h => hj ⟨0,by decide,h⟩
    have hv : ω ∉ active D L 0 := fun ha => hn ha.1
    simp [path,selected,hv]
    linarith
  | succ n ih =>
    have h0 : |D (n+1) ω| ≤ 2*L := le_of_not_gt fun h => hj ⟨_,Nat.lt_succ_self _,h⟩
    have h1 : ω ∉ jump D L (n+1) := by
      rintro ⟨i,hi,hu⟩
      exact hj ⟨i,hi.trans (Nat.lt_succ_self _),hu⟩
    have h2 : ω ∉ event D (10*L) n := fun he => hh (event_inc (Nat.le_succ _) he)
    have step (V : ℕ → Ω → ℝ) :
        path V (n+2) ω = path V (n+1) ω + V (n+1) ω := Finset.sum_range_succ _ _
    rw [step,step]
    by_cases hb : ω ∈ event D L (n+1)
    · have ha : ω ∈ active D L (n+1) := ⟨hb,hh⟩
      rw [selected,ite_eq_left ha,clip,ite_eq_left h0,add_sub_add_right_eq_sub]
      exact ih h1 h2
    have ha : ω ∉ active D L (n+1) := fun hx => hb hx.1
    rw [selected,ite_eq_right ha,off hb,zero_add,sub_zero]
    have hu : |path D (n+1) ω| ≤ L := le_of_not_gt fun h => hb ⟨_,le_rfl,h⟩
    exact (abs_add_le _ _).trans (by linarith)

theorem displacement (hL : 0 ≤ L) (hj : ω ∉ jump D L n) (hh : ω ∈ event D (10*L) n) :
    7 * L < |path (selected D L) n ω| := by
  induction n with
  | zero =>
    have hn : 0 ≤ 10*L := by positivity
    simp [event,path,not_lt.mpr hn] at hh
  | succ n ih =>
    by_cases he : ω ∈ event D (10*L) n
    · have ho : ω ∉ active D L n := fun ha => ha.2 he
      have h1 : ω ∉ jump D L n := by
        rintro ⟨i,hi,hu⟩
        exact hj ⟨i,hi.trans (Nat.lt_succ_self _),hu⟩
      have eq : path (selected D L) (n+1) ω =
          path (selected D L) n ω + selected D L n ω := Finset.sum_range_succ _ _
      rw [eq,selected,ite_eq_right ho,add_zero]
      exact ih h1 he
    rw [event_next] at hh
    have hu : 10*L < |path D (n+1) ω| := Or.resolve_left hh he
    have hb := before hL hj he
    have ht := abs_add_le (path D (n+1) ω - path (selected D L) (n+1) ω)
      (path (selected D L) (n+1) ω)
    rw [sub_add_cancel] at ht
    linarith

end SomeBounds.Decoupling.Travel
end
