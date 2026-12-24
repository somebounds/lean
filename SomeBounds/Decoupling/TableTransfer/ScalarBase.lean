import SomeBounds.Decoupling.TableTransfer.WeightJoint
import SomeBounds.Decoupling.HigherTails
import SomeBounds.Decoupling.PartitionNorms
import SomeBounds.Decoupling.ScalarTails

-- SumBound.lean

/-!
# Collect all fixed slots before comparing a term

Keep the starting entry in every unprocessed, averaged or tested slot.
For a fixed slot sum its labels and average its code with that label's law.
Collecting these sums commutes with the remaining expansion.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.GeneralMoment
open BanachMoments ExplicitRows ProductWeights

variable {D L C : Type*} [Fintype D] [Fintype L] [Fintype C]
  (P : Marginals D L C) (z : D → L × C)

def branch (d : D) (a : L × C) := P.mass d a.1 a.2

def collected (ds ms ws : List D) (j : D) : L × C → ℝ :=
  if j ∈ ds ∨ j ∈ ms ∨ j ∈ ws then point (z j) else branch P j

variable {ms ws ds : List D} {d : D}

omit [Fintype D] [Fintype L] in
lemma move_mean (d : D) (ds ms ws : List D) :
    collected P z (d :: ds) ms ws = collected P z ds (d :: ms) ws := by
  funext j
  simp [collected,or_assoc,or_left_comm]

omit [Fintype D] [Fintype L] in
lemma move_test (d : D) (ds ms ws : List D) :
    collected P z (d :: ds) ms ws = collected P z ds ms (d :: ws) := by
  funext j
  simp [collected,or_assoc,or_left_comm]

omit [Fintype D] [Fintype L] in
lemma move_fixed (hd : d ∉ ds) (hm : d ∉ ms) (hw : d ∉ ws) :
    Function.update (collected P z (d :: ds) ms ws) d (branch P d) = collected P z ds ms ws := by
  funext j
  by_cases hj : j = d <;> simp [hj,collected,hd,hm,hw]

omit [Fintype D] in
lemma old_weight (d : D) (ds ms ws : List D) :
    ∑ a, collected P z (d :: ds) ms ws d a = 1 := by
  simp only [collected,List.mem_cons_self,true_or,↓reduceIte,point]
  rw [sum_eq_single (z d)]
  · simp
  · intro a _ ha
    simp [ha]
  · simp

lemma collect_step (hd : d ∉ ds) (hm : d ∉ ms) (hw : d ∉ ws) (F : (D → L × C) → ℝ) :
    pair (collected P z (d :: ds) ms ws) (fun y => ∑ i, ∑ c, P.mass d i c *
      F (Function.update y d (i,c))) = pair (collected P z ds ms ws) F := by
  have h := replace_weight _ d (branch P d) F (old_weight P z d ds ms ws)
  rw [move_fixed P z hd hm hw] at h
  simp only [Fintype.sum_prod_type,smul_eq_mul,branch] at h
  exact h

lemma collect_add (w : D → L × C → ℝ) (F G : (D → L × C) → ℝ) (a : ℝ) :
    pair w (fun y => F y + a * G y) = pair w F + a * pair w G := by
  simp only [pair,smul_eq_mul,mul_add,sum_add_distrib,Finset.mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun y _ => mul_left_comm _ _ _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (p : ℝ) (h : ArraySpace D L C E)

def accumulated (ds ms ws : List D) :=
  pair (collected P z ds ms ws) (ProductWeights.expand P p h ds ms ws)

theorem step (hd : d ∉ ds) (hm : d ∉ ms) (hw : d ∉ ws) :
    accumulated P z p h (d :: ds) ms ws =
      accumulated P z p h ds (d :: ms) ws + p^(p/2) * accumulated P z p h ds ms (d :: ws) +
      p^p * accumulated P z p h ds ms ws := by
  unfold accumulated
  have hh : ProductWeights.expand P p h (d :: ds) ms ws = fun y =>
      ProductWeights.expand P p h ds (d :: ms) ws y +
      p^(p/2) * ProductWeights.expand P p h ds ms (d :: ws) y +
      p^p * ∑ i, ∑ c, P.mass d i c *
        ProductWeights.expand P p h ds ms ws (Function.update y d (i,c)) := by
    funext y
    rw [ProductWeights.expand]
  rw [hh,collect_add,collect_add,collect_step P z hd hm hw,
    ← move_mean P z d ds ms ws,← move_test P z d ds ms ws]

theorem initial (hs : ∀ j, j ∈ ds) :
    accumulated P z p h ds [] [] = ProductWeights.expand P p h ds [] [] z := by
  have he : collected P z ds [] [] = fun j => point (z j) := by
    funext j
    simp [collected,hs]
  rw [accumulated,he,start]

end SomeBounds.Decoupling.GeneralMoment
end

/-!
# Reindex the fixed slots by a label tuple and a code tuple
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.GeneralMoment
open BanachMoments ExplicitRows ProductWeights

variable {D L C : Type*} {ms ws : List D} (z : D → L × C)

def place (a : (Fixed ms ws → L) × (Fixed ms ws → C)) (j : D) :=
  if hj : ¬(j ∈ ms ∨ j ∈ ws) then (a.1 ⟨j,hj⟩,a.2 ⟨j,hj⟩) else z j

theorem placed (a : (Fixed ms ws → L) × (Fixed ms ws → C)) (j : Fixed ms ws) :
    place z a j.val = (a.1 j,a.2 j) := by
  simp [place,j.property]

theorem place_injective :
    Function.Injective (place (ms := ms) (ws := ws) z) := by
  intro a b h
  have he (j : Fixed ms ws) := ((placed z a j).symm.trans (congrFun h j.val)).trans (placed z b j)
  exact Prod.ext (funext fun j => congrArg Prod.fst (he j)) (funext fun j => congrArg Prod.snd (he j))

variable [Fintype D] [Fintype L] [Fintype C] (P : Marginals D L C)

omit [Fintype L] in
lemma place_mass (a : (Fixed ms ws → L) × (Fixed ms ws → C)) :
    (∏ j : Fixed ms ws, P.mass j.val (a.1 j) (a.2 j)) =
      ∏ j, collected P z [] ms ws j (place z a j) := by
  refine Fintype.prod_of_injective (fun j : Fixed ms ws => j.val) Subtype.val_injective _ _ ?_ ?_
  · intro j hj
    have h : j ∈ ms ∨ j ∈ ws := by
      by_contra hn
      exact hj ⟨⟨j,hn⟩,rfl⟩
    simp [collected,h,place,point]
  intro j
  rw [placed z a j]
  simp [collected,j.property,branch]

omit [Fintype L] in
lemma place_other (y : D → L × C) (hy : y ∉ Set.range (place (ms := ms) (ws := ws) z)) :
    (∏ j, collected P z [] ms ws j (y j)) = 0 := by
  by_contra hn
  apply hy
  refine ⟨(fun j => (y j.val).1,fun j => (y j.val).2),?_⟩
  funext j
  by_cases hj : j ∈ ms ∨ j ∈ ws
  · have he : y j = z j := by
      by_contra h
      exact hn (prod_eq_zero (mem_univ j) (by simp [collected,hj,point,h]))
    simp [place,hj,he]
  simp [place,hj]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (p : ℝ) (h : ArraySpace D L C E)

theorem terminal (ms ws : List D) :
    accumulated P z p h [] ms ws =
      ∑ l : Fixed ms ws → L, ∑ k : Fixed ms ws → C,
        (∏ j, P.mass j.val (l j) (k j)) * value P h ms ws (place z (l,k)) ^ p := by
  let F := fun a : (Fixed ms ws → L) × (Fixed ms ws → C) =>
    (∏ j, P.mass j.val (a.1 j) (a.2 j)) * value P h ms ws (place z a) ^ p
  refine Eq.trans (b := ∑ a, F a) ?_ (Fintype.sum_prod_type F)
  unfold accumulated pair
  symm
  refine Fintype.sum_of_injective (place z) (place_injective z) F _ ?_ ?_
  · intro y hy
    rw [place_other z P y hy,zero_smul]
  intro a
  unfold F
  rw [place_mass z P a,ProductWeights.expand,smul_eq_mul]

end SomeBounds.Decoupling.GeneralMoment
end

/-!
# Banach-valued decoupled sums on general probability spaces

For a fixed split, integrate the p-th power of the mean over the fixed
observations and sum over their labels. Summing the three choices for
each slot yields a bound involving only the original observations.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.GeneralMoment
open BanachMoments ExplicitRows ProductWeights

open FiniteCells SectionBounds

variable {D L S C E : Type*} [Fintype D] [Fintype L] [Fintype C] [MeasurableSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (ν : D → L → Measure S) (g : (D → L) → (D → S) → E) (p : ℝ)

def coefficient (ms ws : List D) :=
  ∑ l : Fixed ms ws → L,
    ∫ a, (∫ b, actual (fun j : Weak ws => ν j.val) (labelAt ms ws) (regroup g l)
      (a,b) ∂sampled ν ms) ^ p ∂outerLaw ν ms ws l

def splits : List D → List D → List D → ℝ
  | [], ms, ws => coefficient ν g p ms ws
  | d :: ds, ms, ws => splits ds (d :: ms) ws + p^(p/2) * splits ds ms (d :: ws) +
      p^p * splits ds ms ws

def bound (ds : List D) := ((1024:ℝ)^p)^ds.length * splits ν g p ds [] []

lemma coefficient_nn (ms ws : List D) : 0 ≤ coefficient ν g p ms ws := by
  refine sum_nonneg fun l _ => integral_nonneg fun a => Real.rpow_nonneg ?_ _
  refine integral_nonneg fun b => ?_
  unfold actual SectionBounds.envelope SectionBounds.peak
  exact Real.iSup_nonneg fun _ => norm_nonneg _

variable {p}
lemma splits_nn (hp : 0 ≤ p) (ds ms ws : List D) : 0 ≤ splits ν g p ds ms ws := by
  induction ds generalizing ms ws with
  | nil => rw [splits]; exact coefficient_nn _ _ _ _ _
  | cons d ds ih =>
    rw [splits]
    exact add_nonneg (add_nonneg (ih _ _) (mul_nonneg (Real.rpow_nonneg hp _) (ih _ _)))
      (mul_nonneg (Real.rpow_nonneg hp _) (ih _ _))

lemma bound_nn (hp : 0 ≤ p) (ds : List D) : 0 ≤ bound ν g p ds :=
  mul_nonneg (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _) (splits_nn ν g hp _ _ _)

variable {ν g} [∀ j i, IsProbabilityMeasure (ν j i)]
  {u : D → L → S → C} (H : Input ν u g)
  (hp : 2 ≤ p) (hg : ∀ t, MemLp (g t) (ENNReal.ofReal p) (Measure.pi (laws ν t)))

include hg hp in
theorem base_bound (z : D → L × C) {ms ws : List D} (hd : ∀ j ∈ ms, j ∉ ws) :
    accumulated (weights H) z p (table ν u g) [] ms ws ≤ coefficient ν g p ms ws := by
  rw [terminal,coefficient]
  exact sum_le_sum fun l _ => exact_power H hp hd hg l
    (fun k => place z (l,k)) (fun k => placed z (l,k))

include hg hp in
set_option maxHeartbeats 800000 in
theorem all_splits (z : D → L × C) (ds ms ws : List D) (hn : ds.Nodup)
    (h₁ : ∀ j ∈ ds, j ∉ ms) (h₂ : ∀ j ∈ ds, j ∉ ws) (h₃ : ∀ j ∈ ms, j ∉ ws) :
    accumulated (weights H) z p (table ν u g) ds ms ws ≤ splits ν g p ds ms ws := by
  induction ds generalizing ms ws with
  | nil =>
    rw [splits]
    exact base_bound H hp hg z h₃
  | cons d ds ih =>
    obtain ⟨hd,ht⟩ := List.nodup_cons.mp hn
    have dm := h₁ d List.mem_cons_self
    have dw := h₂ d List.mem_cons_self
    have tm : ∀ j ∈ ds, j ∉ ms := fun j hj => h₁ j (List.mem_cons_of_mem _ hj)
    have tw : ∀ j ∈ ds, j ∉ ws := fun j hj => h₂ j (List.mem_cons_of_mem _ hj)
    have ha : ∀ j ∈ ds, j ∉ d :: ms := by
      intro j hj
      simp only [List.mem_cons,not_or]
      exact ⟨fun he => hd (he ▸ hj),tm j hj⟩
    have hb : ∀ j ∈ d :: ms, j ∉ ws := by
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hx
      · exact dw
      exact h₃ j hx
    have hc : ∀ j ∈ ds, j ∉ d :: ws := by
      intro j hj
      simp only [List.mem_cons,not_or]
      exact ⟨fun he => hd (he ▸ hj),tw j hj⟩
    have he : ∀ j ∈ ms, j ∉ d :: ws := by
      intro j hj
      simp only [List.mem_cons,not_or]
      exact ⟨fun hh => dm (hh ▸ hj),h₃ j hj⟩
    have h0 : 0 ≤ p := by linarith
    rw [step _ _ _ _ hd dm dw,splits]
    exact add_le_add (add_le_add (ih _ _ ht ha tw hb)
      (mul_le_mul_of_nonneg_left (ih _ _ ht tm hc he) (Real.rpow_nonneg h0 _)))
      (mul_le_mul_of_nonneg_left (ih _ _ ht tm tw h₃) (Real.rpow_nonneg h0 _))

variable {n : ℕ} {ν₀ : D → Fin n → Measure S} [∀ j i, IsProbabilityMeasure (ν₀ j i)]
  {g₀ : (D → Fin n) → (D → S) → E} {ds : List D}

set_option maxHeartbeats 800000 in
theorem moment_tail [CompleteSpace E] (K : Kernels ν₀ g₀ p)
    (hn : ds.Nodup) (hs : ∀ j, j ∈ ds) (hp : 2 ≤ p) :
    (∫ x, ‖original g₀ x‖ ^ p ∂rows ν₀) ≤ bound ν₀ g₀ p ds ∧
    (rows ν₀).real {x | Real.exp 1 * (bound ν₀ g₀ p ds) ^ p⁻¹ < ‖original g₀ x‖} ≤
      Real.exp (-p) := by
  refine mixed_moment_tail K hn hs hp (bound_nn ν₀ g₀ (by linarith) ds) ?_
  intro A z
  rw [table_formula p (K.input hp A) hn z,bound]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← initial _ z _ _ hs]
  exact all_splits (K.input hp A) hp K.finite z ds [] [] hn (by simp) (by simp) (by simp)

end SomeBounds.Decoupling.GeneralMoment
end
