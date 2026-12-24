import SomeBounds.Decoupling.TableTransfer.SliceFirst

/-!
# Sum a terminal contribution over the outer coordinates

These are precisely the labels and observations used in the scalar
partition estimate. The starting entries inside the section are arbitrary.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ScalarSections
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails

variable {D L C : Type*} [Fintype D] [Fintype L] [Fintype C]
  (P : Marginals D L C) (h : ArraySpace D L C ℝ) (z : D → L × C)

variable (ms ws : List D) (I : Finset D)

def keep (I : Finset D) (z : D → L × C) (j : D) :=
  if j ∈ I then point (z j) else branch P j

omit [Fintype L] [Fintype D] in
lemma outer_form : collected P z [] ms ws = keep P (active ms ws) z := by
  funext j
  simp [collected,active,keep]

omit [Fintype L] in
lemma keep_factor (x : Outside I L C) (y : Choices I L C) :
    (∏ j, keep P I z j (join I (x,y) j)) =
      outerWeight P I x * ∏ j : I, point (z j.val) (y j) := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun j => j ∈ I),mul_comm]
  apply congrArg₂ (· * ·)
  · refine prod_congr (by ext; simp) fun j _ => ?_
    simp [keep,j.property,outer,branch]
  refine prod_congr (by ext; simp) fun j _ => ?_
  simp [keep,j.property,BlockTests.inner]

def fill (I : Finset D) (z : D → L × C) (x : Outside I L C) :=
  join I (x,fun j => z j.val)

omit [Fintype D] [Fintype L] [Fintype C] in
lemma read_back (x : Outside I L C) : fixedPart (fill I z x) I = x := by
  funext j
  exact outer _ _ j

theorem sum_kept (H : ArraySpace D L C ℝ) :
    pair (keep P I z) H = ∑ x : Outside I L C, outerWeight P I x * H (fill I z x) := by
  unfold pair
  rw [← (join I).sum_comp (fun a => (∏ j, keep P I z j (a j)) • H a),Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  simp only [keep_factor,smul_eq_mul,mul_assoc,← Finset.mul_sum]
  rw [sum_eq_single (fun j : I => z j.val)]
  · simp [point,fill]
  · intro y _ hy
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
    rw [prod_eq_zero (mem_univ j) (by simp [point,hj]),zero_mul]
  · simp

theorem terminal_sum (p : ℝ) :
    accumulated P z p h [] ms ws =
      ∑ x : Outside (active ms ws) L C, outerWeight P (active ms ws) x *
        value P h ms ws (fill (active ms ws) z x) ^ p := by
  rw [accumulated,outer_form,sum_kept]
  exact sum_congr rfl fun x _ => by rw [ProductWeights.expand]

omit [Fintype D] [Fintype L] [Fintype C] in
lemma card_active (hm : ms.Nodup) (hw : ws.Nodup) (hd : ∀ j ∈ ms, j ∉ ws) :
    (active ms ws).card = ms.length + ws.length := by
  have hs : Disjoint ms.toFinset ws.toFinset :=
    disjoint_left.mpr fun j hj hk => hd j (List.mem_toFinset.mp hj) (List.mem_toFinset.mp hk)
  rw [active,card_union_of_disjoint hs,List.toFinset_card_of_nodup hm,
    List.toFinset_card_of_nodup hw]

lemma square_as_slice (x : Outside I L C) (hi : I ≠ ⊥) :
    √(square P h (fill I z x) I) = sliceNorm P (Finpartition.indiscrete hi) h x := by
  rw [square_energy,read_back,sliceNorm,single_norm _ _ rfl]

end SomeBounds.Decoupling.ScalarSections
end

/-!
# Which splits need an additional estimate?

With no means, take the singleton partition. With at most one test,
the single block supplies the square integral and enough powers of p.
Otherwise the number of tested slots is at most the section size minus one.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ScalarSections
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails

variable {D L C : Type*} [Fintype D] [Fintype L] [Fintype C]
  (P : Marginals D L C) (h : ArraySpace D L C ℝ) (z : D → L × C)

variable (p R : ℝ)

def radius (I : Finset D) (x : Outside I L C) :=
  √(energy P I fun y => h (join I (x,y)))

def Fits : Prop :=
  ∀ I : Finset D, 3 ≤ I.card → ∀ x : Outside I L C, 0 < outerWeight P I x →
    ∃ J : Finpartition I, p ^ (((I.card : ℝ) - 1) / 2) * radius P h I x ≤
      R * (p ^ ((J.parts.card : ℝ) / 2) * sliceNorm P J h x)

variable {p R} {ms ws : List D}

lemma small_block (hp : 2 ≤ p) (hr : 1 ≤ R) (hc : Canonical P h)
    (hm : ms.Nodup) (hd : ∀ j ∈ ms, j ∉ ws) (hs : ws.length ≤ 1)
    (hi : active ms ws ≠ ⊥) (x : Outside (active ms ws) L C) :
    ∃ J : Finpartition (active ms ws),
      p ^ ((ws.length : ℝ) / 2) * value P h ms ws (fill (active ms ws) z x) ≤
      R * (p ^ ((J.parts.card : ℝ) / 2) * sliceNorm P J h x) := by
  refine ⟨Finpartition.indiscrete hi,?_⟩
  rw [← square_as_slice P h z,Finpartition.indiscrete_parts,card_singleton]
  have hp₀ : 1 ≤ p := by linarith
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hr)
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hp₀ (by gcongr))
    (value_energy P h _ hm hd hc) (value_nn _ _ _ _ _) (by positivity)

lemma no_rows (hp : 2 ≤ p) (hr : 1 ≤ R) (hw : ws.Nodup)
    (x : Outside (active [] ws) L C) :
    ∃ J : Finpartition (active [] ws),
      p ^ ((ws.length : ℝ) / 2) * value P h [] ws (fill (active [] ws) z x) ≤
      R * (p ^ ((J.parts.card : ℝ) / 2) * sliceNorm P J h x) := by
  revert x
  rw [show active [] ws = ws.toFinset by simp [active]]
  intro x
  refine ⟨⊥,?_⟩
  rw [Finpartition.card_bot,List.toFinset_card_of_nodup hw]
  have hv := value_pure P h (fill ws.toFinset z x) ws
  rw [read_back] at hv
  have hp₀ : 0 < p := by linarith
  exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans
    (le_mul_of_one_le_left (mul_nonneg (by positivity) (slice_nn _ _ _ _)) hr)

set_option maxHeartbeats 600000 in
theorem choose_block (hp : 2 ≤ p) (hr : 1 ≤ R) (hc : Canonical P h) (hf : ms ≠ [] → 2 ≤ ws.length → Fits P h p R)
    (hm : ms.Nodup) (hw : ws.Nodup) (hd : ∀ j ∈ ms, j ∉ ws)
    (x : Outside (active ms ws) L C) (hx : 0 < outerWeight P (active ms ws) x) :
    ∃ J : Finpartition (active ms ws),
      p ^ ((ws.length : ℝ) / 2) * value P h ms ws (fill (active ms ws) z x) ≤
      R * (p ^ ((J.parts.card : ℝ) / 2) * sliceNorm P J h x) := by
  by_cases hs : ms = []
  · subst ms
    exact no_rows P h z hp hr hw x
  have he := card_active ms ws hm hw hd
  have hm₁ : 1 ≤ ms.length := List.length_pos_iff.mpr hs
  have hi : active ms ws ≠ ⊥ := Finset.card_pos.mp (by omega) |>.ne_empty
  by_cases ht : ws.length ≤ 1
  · exact small_block P h z hp hr hc hm hd ht hi x
  obtain ⟨J,hj⟩ := hf hs (by omega) (active ms ws) (by omega) x hx
  refine ⟨J,le_trans ?_ hj⟩
  have hv := value_energy P h (fill (active ms ws) z x) hm hd hc
  rw [square_energy,read_back] at hv
  have hp₀ : 1 ≤ p := by linarith
  have ha : (ws.length : ℝ) + 1 ≤ ((active ms ws).card : ℝ) := by
    exact_mod_cast (show ws.length + 1 ≤ (active ms ws).card by omega)
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hp₀ (by linarith)) hv
    (value_nn _ _ _ _ _) (by positivity)

end SomeBounds.Decoupling.ScalarSections
end
