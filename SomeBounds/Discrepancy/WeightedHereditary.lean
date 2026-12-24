module

public import SomeBounds.Discrepancy.HereditaryColoring
public import SomeBounds.Discrepancy.LSVRounding
public import SomeBounds.Concentration.BBMLocalBall

/-!
# Weighted hereditary discrepancy and binary rounding

On one event the signed coloring and the binary rounding conclusions each
hold for every subset, every bounded vector of multipliers and every pair
of auxiliary rows. For each conclusion a single choice controls the entire
test class and both auxiliary rows.

The main result is `jointColoring`. The ordinary signed hereditary bound
follows by using unit multipliers and setting the auxiliary rows to zero.
The source is the finite-sample weighted discrepancy lemma in *The Balancing
Act in Causal Inference, Part II*.
-/

@[expose] public noncomputable section

open Finset Set MeasureTheory
open scoped ENNReal
open MendelsonPartialColoring (distSq packSizes packing mendelsonDensity)
open FiniteDudley (HasNet entropyHeight)
namespace SomeBounds.Discrepancy

open BBMLocalBall (popSq empSq localBall rad BBMMeasurable)

/-! ## Rounding on subsets, including infinite test classes -/

section

/-- H bounds hereditary discrepancy if each subset admits a {-1,1} coloring
whose discrepancy is at most H in every direction. The hereditary discrepancy
itself is the least such H. -/
def HereditaryDiscrepancyLE {ι : Type*} (s : Finset ι) (F : Set (ι → ℝ)) (H : ℝ) : Prop :=
  ∀ t ⊆ s, ∃ c : ι → Bool, ∀ f ∈ F,
    |∑ i ∈ t, (if c i then (1:ℝ) else -1)*f i| ≤ H

/-- Linear discrepancy is at most hereditary discrepancy, in the convention with
binary rounding and signed colorings. Lovász, Spencer and Vesztergombi (1986),
“Discrepancy of set-systems and matrices”. The finite-matrix result is proved in LSVRounding. -/
def LinearDiscrepancyTheorem (ι : Type*) : Prop :=
  ∀ (s : Finset ι) (F : Set (ι → ℝ)), F.Finite → ∀ H : ℝ, HereditaryDiscrepancyLE s F H →
    ∀ q : ι → ℝ, (∀ i ∈ s, q i ∈ Set.Icc 0 1) →
      ∃ b : ι → ℕ, (∀ i ∈ s, b i ≤ 1) ∧
        ∀ f ∈ F, |∑ i ∈ s, ((b i : ℝ)-q i)*f i| ≤ H

/-- The realized full-sample H bounds linear rounding on each chosen subset. -/
theorem binary_rounding_on_subsets {ι : Type*} (lsv : LinearDiscrepancyTheorem ι)
    {s : Finset ι} {F : Set (ι → ℝ)} {H : ℝ} (hH : HereditaryDiscrepancyLE s F H) :
    ∀ t ⊆ s, ∀ q : ι → ℝ, (∀ i ∈ t, q i ∈ Set.Icc 0 1) →
      ∃ b : ι → ℕ, (∀ i ∈ t, b i ≤ 1) ∧
        ∀ f ∈ F, |∑ i ∈ t, ((b i : ℝ)-q i)*f i| ≤ H := by
  classical
  intro t ht q hq
  let B := (i : t) → Bool
  let val := fun (b : B) (i : ι) =>
    if hi : i ∈ t then (if b ⟨i,hi⟩ then 1 else 0 : ℕ) else 0
  have small (b : B) (i) (hi : i ∈ t) : val b i ≤ 1 := by
    simp only [val, dite_eq_left hi]
    split <;> decide
  by_contra none
  have witness (b : B) : ∃ f ∈ F, H < |∑ i ∈ t, ((val b i:ℝ)-q i)*f i| := by
    by_contra! good
    exact none ⟨val b, small b, good⟩
  choose bad inF fail using witness
  have finiteBound : HereditaryDiscrepancyLE t (Set.range bad) H := by
    intro u hu
    obtain ⟨c, hc⟩ := hH u (hu.trans ht)
    refine ⟨c, ?_⟩
    rintro f ⟨b, hb⟩
    rw [← hb]
    exact hc (bad b) (inF b)
  obtain ⟨d, hd, valid⟩ := lsv t (Set.range bad) (Set.finite_range bad) H finiteBound q hq
  let b : B := fun i => decide (d i = 1)
  have agree (i) (hi : i ∈ t) : val b i = d i := by
    have h := hd i hi
    rcases (show d i = 0 ∨ d i = 1 by omega) with he | he <;> simp [b, val, hi, he]
  have same : (∑ i ∈ t, ((val b i:ℝ)-q i)*bad b i) = ∑ i ∈ t, ((d i:ℝ)-q i)*bad b i :=
    sum_congr rfl fun i hi => by rw [agree i hi]
  exact (not_lt_of_ge (valid (bad b) ⟨b,rfl⟩)) (same ▸ fail b)

/-- Lovász–Spencer–Vesztergombi in the integer-rounding normalization, as
stated and proved in Bansal's IPCO notes (2019), Theorem 2.1. The row set
and coordinate set form a finite real matrix, and the right side uses signed
hereditary discrepancy on its column restrictions. -/
def LSVIntegerMatrix (ι : Type*) : Prop :=
  ∀ (s : Finset ι) (F : Set (ι → ℝ)), F.Finite → ∀ H : ℝ,
    HereditaryDiscrepancyLE s F H → ∀ q : ι → ℝ, ∃ z : ι → ℤ,
      (∀ i ∈ s, |(z i:ℝ)-q i| < 1) ∧ ∀ f ∈ F, |∑ i ∈ s, ((z i:ℝ)-q i)*f i| ≤ H

theorem lsv_binary {ι : Type*} (published : LSVIntegerMatrix ι) : LinearDiscrepancyTheorem ι := by
  intro s F finite H hered q hq
  obtain ⟨z,close,good⟩ := published s F finite H hered q
  have binary (i : ι) (hi : i ∈ s) : 0 ≤ z i ∧ z i ≤ 1 := by
    have h := abs_lt.mp (close i hi)
    have lo : (-1:ℝ) < z i := by linarith [(hq i hi).1]
    have up : (z i:ℝ) < 2 := by linarith [(hq i hi).2]
    have lo' : (-1:ℤ) < z i := by exact_mod_cast lo
    have up' : z i < 2 := by exact_mod_cast up
    omega
  have id (i : ι) (hi : i ∈ s) : ((z i).toNat:ℝ) = (z i:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (binary i hi).1
  refine ⟨fun i => (z i).toNat,fun i hi => by change (z i).toNat ≤ 1; have := binary i hi; omega,fun f hf => ?_⟩
  have eq : (∑ i ∈ s, (((z i).toNat:ℝ)-q i)*f i) = ∑ i ∈ s, ((z i:ℝ)-q i)*f i :=
    sum_congr rfl (fun i hi => by rw [id i hi])
  rw [eq]
  exact good f hf

def bit (b : Bool) : ℝ := if b then 1 else 0

/-- All three rows use the same selector: the test class and both auxiliary rows. -/
def RoundsTogether {ι : Type*} (I : Finset ι) (F : Set (ι → ℝ))
    (Δ q u v : ι → ℝ) (H C : ℝ) (B : ι → Bool) : Prop :=
  (∀ f ∈ F, |∑ i ∈ I, (bit (B i) - q i) * Δ i * f i| ≤ H) ∧
  |∑ i ∈ I, (bit (B i) - q i) * u i| ≤ C ∧
  |∑ i ∈ I, (bit (B i) - q i) * v i| ≤ C

/-- The test functions and the two extra rows are evaluated on one coloring. -/
def ColorsTogether {ι : Type*} (I : Finset ι) (F : Set (ι → ℝ))
    (Δ u v : ι → ℝ) (H C : ℝ) (e : ι → Bool) : Prop :=
  (∀ f ∈ F, |∑ i ∈ I, (if e i then (1:ℝ) else -1) * Δ i * f i| ≤ H) ∧
  |∑ i ∈ I, (if e i then (1:ℝ) else -1) * u i| ≤ C ∧
  |∑ i ∈ I, (if e i then (1:ℝ) else -1) * v i| ≤ C

/-- Apply the published finite-matrix LSV theorem to all three normalized
rows. Its finite-witness extension handles infinite test classes. -/
theorem roundsTogether_of_hereditary {ι : Type*} (I : Finset ι) (F : Set (ι → ℝ))
    (Δ q u v : ι → ℝ) {H C : ℝ} (hH : 0 < H) (hC : 0 < C)
    (published : LSVIntegerMatrix ι) (hq : ∀ i ∈ I, q i ∈ Set.Icc 0 1)
    (hereditary : ∀ S ⊆ I, ∃ e, ColorsTogether S F Δ u v H C e) :
    ∃ B, RoundsTogether I F Δ q u v H C B := by
  classical
  let G := insert (fun i => u i/C) (insert (fun i => v i/C)
    ((fun (f : ι → ℝ) i => Δ i*f i/H) '' F))
  have hered : HereditaryDiscrepancyLE I G 1 := by
    intro S hs
    obtain ⟨e,hf,hu,hv⟩ := hereditary S hs
    refine ⟨e,?_⟩
    intro g hg
    rcases hg with rfl | rfl | ⟨f,hf',rfl⟩
    · simpa only [← mul_div_assoc,← sum_div,abs_div,abs_of_pos hC,div_le_one hC] using hu
    · simpa only [← mul_div_assoc,← sum_div,abs_div,abs_of_pos hC,div_le_one hC] using hv
    · simpa only [← mul_div_assoc,← mul_assoc,← sum_div,abs_div,abs_of_pos hH,div_le_one hH]
        using hf f hf'
  obtain ⟨b,binary,good⟩ := binary_rounding_on_subsets (lsv_binary published)
    hered I Finset.Subset.rfl q hq
  let B := fun i => decide (b i = 1)
  have eq (i : ι) (hi : i ∈ I) : bit (B i) = (b i : ℝ) := by
    have h := binary i hi
    rcases (show b i = 0 ∨ b i = 1 by omega) with z | z <;> simp [B,bit,z]
  have check (g : ι → ℝ) (hg : g ∈ G) :
      |∑ i ∈ I, (bit (B i)-q i)*g i| ≤ 1 := by
    have id : (∑ i ∈ I, (bit (B i)-q i)*g i) = ∑ i ∈ I, ((b i:ℝ)-q i)*g i :=
      sum_congr rfl (fun i hi => by rw [eq i hi])
    rw [id]
    exact good g hg
  refine ⟨B,fun f hf => ?_,?_,?_⟩
  · have h := check _ (mem_insert_of_mem _ (mem_insert_of_mem _ ⟨f,hf,rfl⟩))
    simpa only [← mul_div_assoc,← mul_assoc,← sum_div,abs_div,abs_of_pos hH,div_le_one hH] using h
  · have h := check _ (mem_insert _ _)
    simpa only [← mul_div_assoc,← sum_div,abs_div,abs_of_pos hC,div_le_one hC] using h
  · have h := check _ (mem_insert_of_mem _ (mem_insert _ _))
    simpa only [← mul_div_assoc,← sum_div,abs_div,abs_of_pos hC,div_le_one hC] using h

end

/-! ## From population to empirical covers -/

section

variable {X : Type*} [MeasurableSpace X]

def Star (F : Set (X → ℝ)) : Prop :=
  ∀ f ∈ F, ∀ a ∈ Icc (0:ℝ) 1, (fun x => a * f x) ∈ F

omit [MeasurableSpace X] in
theorem star_zero {F : Set (X → ℝ)} (star : Star F) (nonempty : F.Nonempty) :
    (fun _ => (0:ℝ)) ∈ F := by
  obtain ⟨f,hf⟩ := nonempty
  simpa only [zero_mul] using star f hf 0 ⟨le_rfl,zero_le_one⟩

theorem popSq_scale (P : Measure X) (f : X → ℝ) (a : ℝ) :
    popSq P (fun x => a*f x) = a^2*popSq P f := by
  simp only [popSq, mul_pow, integral_const_mul]

omit [MeasurableSpace X] in
theorem empSq_scale {n : ℕ} (x : Fin n → X) (f : X → ℝ) (a : ℝ) :
    empSq x (fun y => a*f y) = a^2*empSq x f := by
  simp only [empSq, mul_pow, ← mul_sum]
  ring

/-- Extend the local inclusion on a single realized sample along the ray through f. -/
theorem star_norm {n : ℕ} (P : Measure X) (x : Fin n → X)
    {F : Set (X → ℝ)} (star : Star F) {r : ℝ} (hr : 0 < r)
    (localBound : ∀ f ∈ localBall P F (r^2), empSq x f ≤ 2*r^2) :
    ∀ f ∈ F, Real.sqrt (empSq x f) ≤ Real.sqrt 2 * max (Real.sqrt (popSq P f)) r := by
  intro f hf
  let p := Real.sqrt (popSq P f)
  have hp : 0 ≤ p := Real.sqrt_nonneg _
  have hp2 : p^2 = popSq P f := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have hb : empSq x f ≤ 2 * (max p r)^2 := by
    rcases le_total p r with h | h
    · rw [max_eq_right h]
      exact localBound f ⟨hf, hp2 ▸ pow_le_pow_left₀ hp h 2⟩
    · rw [max_eq_left h]
      have pp := hr.trans_le h
      have scaled := star f hf (r/p) ⟨div_nonneg hr.le hp, (div_le_one pp).mpr h⟩
      have id : (r/p)^2 * popSq P f = r^2 := by rw [← hp2]; field_simp
      have inBall : (fun y => (r/p)*f y) ∈ localBall P F (r^2) :=
        ⟨scaled, by rw [popSq_scale,id]⟩
      have est := localBound _ inBall
      rw [empSq_scale,div_pow] at est
      have positive : 0 < r^2 := sq_pos_of_pos hr
      apply (le_of_mul_le_mul_left _ positive)
      calc
        r^2 * empSq x f = p^2 * (r^2/p^2 * empSq x f) := by field_simp
        _ ≤ p^2 * (2*r^2) := mul_le_mul_of_nonneg_left est (sq_nonneg _)
        _ = r^2 * (2*p^2) := by ring
  have hs := Real.sqrt_le_sqrt hb
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_sq (hp.trans (le_max_left _ _))] at hs
  exact hs

/-- The norm-comparison lemma with its printed constants and simultaneous quantifier. -/
theorem empirical_population_norm {n : ℕ} (P : Measure X) [IsProbabilityMeasure P]
    (bbm : BBMLocalBall.LocalBallBound P n) (hn : 0 < n) {F : Set (X → ℝ)} (star : Star F)
    {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (hm : BBMMeasurable P F (r^2))
    (bound : ∀ f ∈ F, ∀ x, |f x| ≤ b)
    (fixed : 20*b*rad P n (localBall P F (r^2)) ≤ r^2) :
    (Measure.pi fun _ : Fin n => P).real {x | ∃ f ∈ F,
      Real.sqrt 2 * max (Real.sqrt (popSq P f)) r < Real.sqrt (empSq x f)}
      ≤ Real.exp (-(n*r^2/(22*b^2))) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let t := (n:ℝ)*r^2/(22*b^2)
  have ht : 0 < t := by dsimp [t]; positivity
  have id : 11*b^2*t/n = r^2/2 := by dsimp [t]; field_simp; ring
  have h := bbm F b (r^2) t hn hb ht hm bound (by rw [id]; linarith)
  apply le_trans (measureReal_mono _) h
  rintro x ⟨f,hf,fail⟩
  by_contra outside
  exact (not_lt_of_ge (star_norm P x star hr (fun g hg =>
    le_of_not_gt fun bad => outside ⟨g,hg,bad⟩) f hf)) fail

def differences (F : Set (X → ℝ)) : Set (X → ℝ) :=
  {d | ∃ f ∈ F, ∃ g ∈ F, d = fun x => f x-g x}

omit [MeasurableSpace X] in
theorem differences_star {F : Set (X → ℝ)} (h : Star F) : Star (differences F) := by
  rintro _ ⟨f,hf,g,hg,rfl⟩ a ha
  exact ⟨_,h f hf a ha,_,h g hg a ha,funext fun x => mul_sub a (f x) (g x)⟩

omit [MeasurableSpace X] in
theorem differences_bound {F : Set (X → ℝ)} {b : ℝ}
    (h : ∀ f ∈ F, ∀ x, |f x| ≤ b) : ∀ d ∈ differences F, ∀ x, |d x| ≤ 2*b := by
  rintro _ ⟨f,hf,g,hg,rfl⟩ x
  exact (abs_sub (f x) (g x)).trans (by linarith [h f hf x,h g hg x])

theorem difference_norm {n : ℕ} (P : Measure X) [IsProbabilityMeasure P]
    (bbm : BBMLocalBall.LocalBallBound P n) (hn : 0 < n) {F : Set (X → ℝ)} (star : Star F)
    {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (hm : BBMMeasurable P (differences F) (r^2))
    (bound : ∀ f ∈ F, ∀ x, |f x| ≤ b)
    (fixed : 40*b*rad P n (localBall P (differences F) (r^2)) ≤ r^2) :
    (Measure.pi fun _ : Fin n => P).real {x | ∃ d ∈ differences F,
      Real.sqrt 2 * max (Real.sqrt (popSq P d)) r < Real.sqrt (empSq x d)}
      ≤ Real.exp (-(n*r^2/(88*b^2))) := by
  convert empirical_population_norm P bbm hn (differences_star star)
    (show 0 < 2*b by positivity) hr hm (differences_bound bound) (by linarith) using 1
  ring_nf

/-- Any population net transfers on the same event to every nonempty subset.
Distances and the radius are squared, as in the shared HasNet interface. -/
theorem subset_net {n : ℕ} (P : Measure X) (x : Fin n → X) (hn : 0 < n)
    (F : Set (X → ℝ)) {r δ : ℝ} (hδ : 0 ≤ δ)
    (comparison : ∀ d ∈ differences F,
      Real.sqrt (empSq x d) ≤ Real.sqrt 2 * max (Real.sqrt (popSq P d)) r)
    {m : ℕ} (population : HasNet
      (fun f g : F => popSq P (fun y => f.val y-g.val y)) (δ^2) m)
    (I : Finset (Fin n)) (hi : I.Nonempty) :
    HasNet (fun f g : F => (∑ i ∈ I, (f.val (x i)-g.val (x i))^2)/I.card)
      ((2*n/(I.card:ℝ))*(max δ r)^2) m := by
  obtain ⟨C,hC,net⟩ := population
  refine ⟨C,hC,fun f => ?_⟩
  obtain ⟨g,hg,hd⟩ := net f
  refine ⟨g,hg,?_⟩
  let d := fun y => f.val y - g.val y
  have h := comparison d ⟨f,f.property,g,g.property,rfl⟩
  have hp : Real.sqrt (popSq P d) ≤ δ := (Real.sqrt_le_sqrt hd).trans_eq (Real.sqrt_sq hδ)
  have h' := h.trans (mul_le_mul_of_nonneg_left (max_le_max_right r hp) (Real.sqrt_nonneg _))
  have nn : 0 ≤ empSq x d := by unfold empSq; positivity
  have s := pow_le_pow_left₀ (Real.sqrt_nonneg _) h' 2
  rw [Real.sq_sqrt nn,mul_pow,Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))] at s
  have npos : 0 < (n:ℝ) := by exact_mod_cast hn
  have ipos : 0 < (I.card:ℝ) := by exact_mod_cast hi.card_pos
  have allSum := (div_le_iff₀ npos).mp s
  have subSum : (∑ i ∈ I, (d (x i))^2) ≤ ∑ i, (d (x i))^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
  apply (div_le_iff₀ ipos).mpr
  exact (subSum.trans allSum).trans_eq (by field_simp)

end

/-! ## Cover sizes -/

section

variable {A : Type*}

def tower (s : ℕ) : ℕ := 2^(2^s)

noncomputable def leastCover {d : A → A → ℝ} {u : ℝ}
    (finite : ∃ m, HasNet d u m) : ℕ := by
  classical
  exact Nat.find finite

/-- With a finite cover, the logarithmic condition is exactly
the HasNet condition on the minimal number of centers. -/
theorem cover_at_resolution {d : A → A → ℝ} {u : ℝ} [Nonempty A] (s : ℕ)
    (finite : ∃ m, HasNet d u m) :
    Real.log (leastCover finite:ℝ) / Real.log 2 ≤ ((2^s : ℕ):ℝ) ↔
      HasNet d u (tower s) := by
  classical
  let k := Nat.find finite
  have best : HasNet d u k := Nat.find_spec finite
  have positive : 0 < k := by
    obtain ⟨C,hC,net⟩ := best
    obtain ⟨a,ha,_⟩ := net (Classical.arbitrary A)
    exact (Finset.card_pos.mpr ⟨a,ha⟩).trans_le hC
  change Real.log (k:ℝ)/Real.log 2 ≤ ((2^s : ℕ):ℝ) ↔ _
  rw [div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)),← Real.log_pow,
    Real.log_le_log_iff (Nat.cast_pos.mpr positive) (by positivity)]
  have eq : (2:ℝ)^(2^s : ℕ) = (tower s:ℝ) := by simp [tower]
  rw [eq,Nat.cast_le]
  constructor
  · intro budget
    obtain ⟨C,hC,net⟩ := best
    exact ⟨C,hC.trans budget,net⟩
  · exact Nat.find_min' finite

theorem tower_budget (s : ℕ) : 2*(tower s:ℝ) ≤
    (tower (s+1):ℝ)*(2:ℝ)^(((s:ℝ)+1)/2) := by
  have p : 1 ≤ 2^s := Nat.one_le_pow _ _ (by decide)
  have two : 2 ≤ tower s := by
    dsimp [tower]
    exact (show 2^1 ≤ 2^(2^s) from Nat.pow_le_pow_right (by decide) p)
  have next : tower (s+1) = (tower s)^2 := by
    simp only [tower,Nat.pow_succ 2 s,← pow_mul]
  have rad : (1:ℝ) ≤ (2:ℝ)^(((s:ℝ)+1)/2) := Real.one_le_rpow (by norm_num) (by positivity)
  rw [next,Nat.cast_pow]
  have h : (2:ℝ) ≤ tower s := by exact_mod_cast two
  nlinarith [mul_nonneg (sq_nonneg (tower s:ℝ)) (sub_nonneg.mpr rad),
    mul_nonneg (show 0 ≤ (tower s:ℝ) by positivity) (sub_nonneg.mpr h)]

def expo (y : ℝ) := Real.exp y/(1-Real.exp y)

end

/-! ## Simultaneous control -/

section

variable {A ι X : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
/-- A single coordinatewise contraction transports every center of a net. -/
theorem weighted_net (I : Finset ι) (v : A → ι → ℝ) (Δ : ι → ℝ) {D : ℝ}
    (hΔ : ∀ i ∈ I, |Δ i| ≤ D) {l : ℝ} {m : ℕ}
    (net : HasNet (distSq I v) (l^2) m) :
    HasNet (distSq I (fun a i => Δ i*v a i)) ((D*l)^2) m := by
  obtain ⟨S,hS,cover⟩ := net
  refine ⟨S,hS,fun a => ?_⟩
  obtain ⟨b,hb,hd⟩ := cover a
  refine ⟨b,hb,?_⟩
  calc
    _ ≤ ∑ i ∈ I, D^2*(v a i-v b i)^2 := by
      apply sum_le_sum
      intro i hi
      have h := pow_le_pow_left₀ (abs_nonneg (Δ i)) (hΔ i hi) 2
      rw [sq_abs] at h
      simpa [← mul_sub,mul_pow] using mul_le_mul_of_nonneg_right h (sq_nonneg (v a i-v b i))
    _ ≤ _ := by rw [← mul_sum,mul_pow]; exact mul_le_mul_of_nonneg_left hd (sq_nonneg D)

def auxConstant (C : ℝ) := 96*stageConstant C

/-- Choose the auxiliary amplitude at the final class discrepancy scale.
Dividing the two extra row bounds by that amplitude leaves a constant. -/
theorem weighted_simultaneous (I : Finset ι) (v : A → ι → ℝ) (u₁ u₂ Δ : ι → ℝ)
    {C b D : ℝ} (pc : Mendelson35 ι (A ⊕ Bool) C) (hC : 0 ≤ C) (hb : 0 < b) (hD : 0 < D)
    (zero : ∃ a, ∀ i ∈ I, v a i = 0) (bound : ∀ a i, i ∈ I → |v a i| ≤ b)
    (hΔ : ∀ i ∈ I, |Δ i| ≤ D) (hu₁ : ∀ i ∈ I, |u₁ i| ≤ 1) (hu₂ : ∀ i ∈ I, |u₂ i| ≤ 1)
    {N : ℝ → ℕ} (hN : IntegrableOn (entropyHeight N) (Ioc 0 1)) {m : ℕ} (hm : 1 ≤ m)
    (allNets : EmpiricalCovers I v b N) {K : ℝ} (hK : 0 ≤ K) (w : ℝ)
    (coarse : ∀ S ⊆ I, S.Nonempty → K ≤ Real.sqrt S.card → ∀ t ∈ Ioc (0:ℝ) 1, w < t →
      HasNet (distSq S v) ((b*Real.sqrt S.card*t)^2) m) :
    ∃ e, ColorsTogether I (range v) Δ u₁ u₂
      (auxConstant C*(D*b)*(2*m + Real.sqrt I.card*J N w + K*J N 1)) (auxConstant C) e := by
  let R := 2*(m:ℝ) + Real.sqrt I.card*J N w + K*J N 1
  let B := D*b
  have hp : 0 < B := mul_pos hD hb
  have hR : 1 ≤ R := by
    have m1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    dsimp [R]
    linarith [mul_nonneg (Real.sqrt_nonneg (I.card:ℝ)) (entropy_nonneg N w),mul_nonneg hK (entropy_nonneg N 1)]
  let u := fun (z : Bool) => if z then u₂ else u₁
  obtain ⟨z,hz⟩ := zero
  have net' (S : Finset ι) (hs : S ⊆ I) (t : ℝ) {l : ℕ}
      (h : HasNet (distSq S v) ((b*Real.sqrt S.card*t)^2) l) :
      HasNet (distSq S (fun a i => Δ i*v a i)) ((B*Real.sqrt S.card*t)^2) l := by
    convert weighted_net S v Δ (fun i hi => hΔ i (hs hi)) h using 1
    dsimp [B]
    ring
  obtain ⟨e,he⟩ := withAux_coloring I (fun a i => Δ i*v a i) u pc hC hp hR
    ⟨z,fun i hi => by rw [hz i hi,mul_zero]⟩
    (fun a i hi => (abs_mul _ _).le.trans (mul_le_mul (hΔ i hi) (bound a i hi) (abs_nonneg _) hD.le))
    (fun b i hi => by cases b <;> simp [u,hu₁ i hi,hu₂ i hi]) hN hm
    (fun S hs hn t ht => net' S hs t (allNets S hs hn t ht)) hK w
    (fun S hs hn hk t ht hw => net' S hs t (coarse S hs hn hk t ht hw))
  have id : 8*(4*stageConstant C)*B*(2*((m:ℝ)+R) + Real.sqrt I.card*J N w + K*J N 1) =
      auxConstant C*B*R := by dsimp [R,auxConstant]; ring
  have aux (b : Bool) : |∑ i ∈ I, (if e i then (1:ℝ) else -1)*u b i| ≤ auxConstant C := by
    have h := he (.inr b)
    rw [id] at h
    change |∑ i ∈ I, (if e i then (1:ℝ) else -1)*(B*R*u b i)| ≤ _ at h
    have h' : (∑ i ∈ I, (if e i then (1:ℝ) else -1)*(B*R*u b i)) =
        (∑ i ∈ I, (if e i then (1:ℝ) else -1)*u b i)*(B*R) := by rw [sum_mul]; congr 1; ext i; ring
    have p := mul_pos hp (lt_of_lt_of_le zero_lt_one hR)
    rw [h',abs_mul,abs_of_pos p,show auxConstant C*B*R = auxConstant C*(B*R) by ring] at h
    exact (mul_le_mul_iff_left₀ p).mp h
  refine ⟨e,?_,by simpa [u] using aux false,by simpa [u] using aux true⟩
  rintro _ ⟨a,rfl⟩
  have h := (he (.inl a)).trans_eq id
  simpa only [withAux,Sum.elim_inl,B,R,← mul_assoc] using h


variable [MeasurableSpace X]

def sampleBudget (n k m : ℕ) (N : ℝ → ℕ) (b δ r : ℝ) :=
  2*(m:ℝ) + Real.sqrt k*J N (Real.sqrt 2*Real.sqrt (Real.log (Real.exp 1*n))*max δ r/b) +
    (Real.sqrt n/Real.sqrt (Real.log (Real.exp 1*n)))*J N 1

theorem sampleBudget_mono {n k l m : ℕ} (N : ℝ → ℕ) (b δ r : ℝ) (h : k ≤ l) :
    sampleBudget n k m N b δ r ≤ sampleBudget n l m N b δ r := by
  unfold sampleBudget
  gcongr
  exact entropy_nonneg ..

def sampledRows {n : ℕ} (F : Set (X → ℝ)) (x : Fin n → X) : Set (Fin n → ℝ) :=
  range (fun (a : F) i => a.val (x i))

theorem sampled_weighted_coloring {n : ℕ} (hn : 0 < n) {F : Set (X → ℝ)} [Nonempty F]
    (P : Measure X) (x : Fin n → X) (I : Finset (Fin n)) {C b D r δ : ℝ}
    (Δ u₁ u₂ : Fin n → ℝ) (pc : Mendelson35 (Fin n) (F ⊕ Bool) C) (hC : 0 ≤ C)
    (hb : 0 < b) (hD : 0 < D) (zero : (fun _ => (0:ℝ)) ∈ F) (bound : ∀ f ∈ F, ∀ z, |f z| ≤ b)
    (hΔ : ∀ i ∈ I, |Δ i| ≤ D) (hu₁ : ∀ i ∈ I, |u₁ i| ≤ 1) (hu₂ : ∀ i ∈ I, |u₂ i| ≤ 1)
    (hδ : 0 ≤ δ) (comp : ∀ d ∈ differences F, Real.sqrt (empSq x d) ≤
      Real.sqrt 2 * max (Real.sqrt (popSq P d)) r)
    (N : ℝ → ℕ) (hN : IntegrableOn (entropyHeight N) (Ioc 0 1))
    (nets : EmpiricalCovers I (fun (a : F) i => a.val (x i)) b N)
    {m : ℕ} (hm : 1 ≤ m) (pop : HasNet
      (fun a g : F => popSq P (fun y => a.val y-g.val y)) (δ^2) m) :
    ∃ e, ColorsTogether I (sampledRows F x) Δ u₁ u₂
      (auxConstant C*(D*b)*sampleBudget n I.card m N b δ r) (auxConstant C) e := by
  let L := Real.sqrt (Real.log (Real.exp 1*n))
  have nn : 0 < (n:ℝ) := by exact_mod_cast hn
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have lr : 1 ≤ Real.log (Real.exp 1*n) := by
    rw [Real.log_mul (Real.exp_pos _).ne' nn.ne',Real.log_exp]
    linarith [Real.log_nonneg n1]
  have lp : 0 < L := Real.sqrt_pos.mpr (by linarith)
  have rn := Real.sqrt_pos.mpr nn
  have mr : 0 ≤ max δ r := hδ.trans (le_max_left _ _)
  let v := fun (a : F) i => a.val (x i)
  let w := Real.sqrt 2*L*(max δ r)/b
  have coarse (S : Finset (Fin n)) (_hs : S ⊆ I) (hs : S.Nonempty)
      (hsize : Real.sqrt n / L ≤ Real.sqrt S.card) (t : ℝ) (_ht : t ∈ Ioc (0:ℝ) 1)
      (hw : w < t) : HasNet (distSq S v) ((b*Real.sqrt S.card*t)^2) m := by
    obtain ⟨cent,hcent,net⟩ := subset_net P x hn F hδ comp pop S hs
    refine ⟨cent,hcent,fun a => ?_⟩
    obtain ⟨g,hg,close⟩ := net a
    have ks : 0 < (S.card:ℝ) := by exact_mod_cast hs.card_pos
    have rs := Real.sqrt_pos.mpr ks
    have h₁ := (div_le_iff₀ lp).mp hsize
    have h₂ := (div_lt_iff₀ hb).mp hw
    have h₃ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg (Real.sqrt_nonneg 2) mr)
    have h₄ := mul_le_mul_of_nonneg_left h₂.le rs.le
    have h₅ : Real.sqrt 2*Real.sqrt n*max δ r ≤ b*Real.sqrt S.card*t := by linarith
    have sq := pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt 2*Real.sqrt n*max δ r) h₅ 2
    rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sq_sqrt nn.le] at sq
    refine ⟨g,hg,?_⟩
    have z := (div_le_iff₀ ks).mp close
    change distSq S v a g ≤ (2*n/(S.card:ℝ))*(max δ r)^2*S.card at z
    exact z.trans ((show (2*(n:ℝ)/S.card)*(max δ r)^2*S.card = 2*n*(max δ r)^2 by field_simp).le.trans sq)
  exact weighted_simultaneous I v u₁ u₂ Δ pc hC hb hD ⟨⟨_,zero⟩,fun _ _ => rfl⟩
    (fun a i _ => bound a.val a.property (x i)) hΔ hu₁ hu₂ hN hm nets
    (div_nonneg rn.le lp.le) w coarse

def UniformWeightedEvent {n : ℕ} (F : Set (X → ℝ)) (x : Fin n → X) (P : Measure X)
    (C b r : ℝ) (N : ℝ → ℕ) : Prop :=
  ∀ (I : Finset (Fin n)) (s : ℕ) (δ : ℝ), 0 ≤ δ → HasNet
    (fun a g : F => popSq P (fun y => a.val y-g.val y)) (δ^2) (tower s) →
    ∀ (D : ℝ), 0 < D → ∀ (Δ u v : Fin n → ℝ), (∀ i ∈ I, |Δ i| ≤ D) →
      (∀ i ∈ I, |u i| ≤ 1) → (∀ i ∈ I, |v i| ≤ 1) →
      let H := auxConstant C*(D*b)*sampleBudget n I.card (tower s) N b δ r
      (∃ e, ColorsTogether I (sampledRows F x) Δ u v H (auxConstant C) e) ∧
      (∀ q : Fin n → ℝ, (∀ i ∈ I, q i ∈ Set.Icc 0 1) →
        ∃ B, RoundsTogether I (sampledRows F x) Δ q u v H (auxConstant C) B)

/-- The very same unweighted difference-norm event gives both weighted conclusions
simultaneously over all subsets, all multipliers, both auxiliary rows and all resolutions. -/
theorem finite_sample_weighted {n : ℕ} (P : Measure X) [IsProbabilityMeasure P]
    (hn : 0 < n) {F : Set (X → ℝ)} [Nonempty F] (bbm : BBMLocalBall.LocalBallBound P n)
    {C b r : ℝ} (pc : Mendelson35 (Fin n) (F ⊕ Bool) C) (published : LSVIntegerMatrix (Fin n))
    (hC : 0 ≤ C) (star : Star F) (hb : 0 < b) (hr : 0 < r)
    (hm : BBMMeasurable P (differences F) (r^2)) (bound : ∀ f ∈ F, ∀ x, |f x| ≤ b)
    (fixed : 40*b*rad P n (localBall P (differences F) (r^2)) ≤ r^2)
    (N : ℝ → ℕ) (hN : IntegrableOn (entropyHeight N) (Ioc 0 1))
    (nets : ∀ x : Fin n → X, EmpiricalCovers univ (fun (a : F) i => a.val (x i)) b N) :
    (Measure.pi fun _ : Fin n => P).real {x | ¬ UniformWeightedEvent F x P C b r N}
      ≤ Real.exp (-(n*r^2/(88*b^2))) := by
  apply le_trans (measureReal_mono _) (difference_norm P bbm hn star hb hr hm bound fixed)
  intro x bad
  by_contra outside
  apply bad
  intro I s δ hδ pop D hD Δ u v hΔ hu hv
  have comp d (hd : d ∈ differences F) := le_of_not_gt (fun lt => outside ⟨d,hd,lt⟩)
  obtain ⟨⟨f,hf⟩⟩ := (inferInstance : Nonempty F)
  have zero := star_zero star ⟨f,hf⟩
  have one : 1 ≤ tower s := Nat.one_le_pow _ _ (by decide)
  have cpos : 0 < auxConstant C := by dsimp [auxConstant]; have := stageConstant_ge_one hC; positivity
  have pre := mul_pos cpos (mul_pos hD hb)
  have hered (S : Finset (Fin n)) (hs : S ⊆ I) := sampled_weighted_coloring hn P x S Δ u v pc hC
    hb hD zero bound (fun i hi => hΔ i (hs hi)) (fun i hi => hu i (hs hi))
    (fun i hi => hv i (hs hi)) hδ comp N hN (fun T _ ht => nets x T (subset_univ _) ht) one pop
  refine ⟨hered I Finset.Subset.rfl,fun q hq => ?_⟩
  have pos : 0 < sampleBudget n I.card (tower s) N b δ r := by
    dsimp [sampleBudget]
    have positive : 0 < (tower s:ℝ) := by exact_mod_cast one
    have j := entropy_nonneg N (Real.sqrt 2*Real.sqrt (Real.log (Real.exp 1*n))*max δ r/b)
    have j1 := entropy_nonneg N 1
    positivity
  apply roundsTogether_of_hereditary I (sampledRows F x) Δ q u v (mul_pos pre pos) cpos published hq
  intro S hs
  obtain ⟨e,main,first,second⟩ := hered S hs
  exact ⟨e,fun f hf => (main f hf).trans (mul_le_mul_of_nonneg_left
    (sampleBudget_mono N b δ r (card_le_card hs)) pre.le),first,second⟩

end

/-! ## The normalized bound -/

section

/-- The raw test-row budget, divided by √n, is at most the exact four-term
right side in the entropy bound with the overall universal constant removed. -/
theorem sampleBudget_div_le {n k : ℕ} (hn : 0 < n) (s : ℕ) (N : ℝ → ℕ) (b δ r : ℝ) :
    sampleBudget n k (tower s) N b δ r / Real.sqrt n ≤
      (s:ℝ)*Real.sqrt (k/(n:ℝ))*expo (-(tower (s+1):ℝ)) +
      (tower (s+1):ℝ)*(2:ℝ)^(((s:ℝ)+1)/2)/Real.sqrt n +
      Real.sqrt (k/(n:ℝ))*J N (Real.sqrt 2*Real.sqrt (Real.log (Real.exp 1*n))*max δ r/b) +
      J N 1/Real.sqrt (Real.log (Real.exp 1*n)) := by
  let L := Real.sqrt (Real.log (Real.exp 1*n))
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have rn := Real.sqrt_pos.mpr np
  have tb := div_le_div_of_nonneg_right (tower_budget s) rn.le
  have neg : -(tower (s+1):ℝ) < 0 := neg_lt_zero.mpr (by dsimp [tower]; positivity)
  have h : 0 ≤ expo (-(tower (s+1):ℝ)) :=
    div_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr neg.le))
  have extra := mul_nonneg (mul_nonneg (Nat.cast_nonneg s) (Real.sqrt_nonneg (k/(n:ℝ)))) h
  rw [Real.sqrt_div (Nat.cast_nonneg _)] at extra ⊢
  unfold sampleBudget
  have id (a c d e f : ℝ) : (a+c*d+(Real.sqrt n/e)*f)/Real.sqrt n =
      a/Real.sqrt n+(c/Real.sqrt n)*d+f/e := by
    simp only [add_div]
    rw [show Real.sqrt n/e*f/Real.sqrt n = f/e by field_simp]
    ring
  rw [id]
  linarith only [tb,extra]

end


/-- With probability at least 1 − exp(−nr²/(88b²)), one event controls
all subsets, bounded multipliers, auxiliary rows, resolutions and fractional
rounding targets. All three input inequalities are discharged here. -/
theorem jointColoring {X : Type*} [MeasurableSpace X] {n : ℕ} (P : Measure X) [IsProbabilityMeasure P]
    (hn : 0 < n) {F : Set (X → ℝ)} [Nonempty F] {b r : ℝ}
    (star : Star F) (hb : 0 < b) (hr : 0 < r)
    (hm : BBMMeasurable P (differences F) (r^2)) (bound : ∀ f ∈ F, ∀ x, |f x| ≤ b)
    (fixed : 40*b*rad P n (localBall P (differences F) (r^2)) ≤ r^2)
    (N : ℝ → ℕ) (hN : IntegrableOn (entropyHeight N) (Ioc 0 1))
    (nets : ∀ x : Fin n → X, EmpiricalCovers Finset.univ (fun (a : F) i => a.val (x i)) b N) :
    (Measure.pi fun _ : Fin n => P).real
      {x | ¬ UniformWeightedEvent F x P MendelsonPartialColoring.C b r N}
      ≤ Real.exp (-(n*r^2/(88*b^2))) :=
  finite_sample_weighted P hn (BBMLocalBall.local_ball P n)
    MendelsonPartialColoring.mendelson35
    LSVRounding.lsvIntegerMatrix
    MendelsonPartialColoring.C_pos.le star hb hr hm bound fixed N hN nets

/-- On the same event every restriction admits one signing that controls
every test. The budget uses the size of that restriction. -/
theorem UniformWeightedEvent.unweighted {X : Type*} [MeasurableSpace X] {n : ℕ}
    {F : Set (X → ℝ)} {x : Fin n → X} {P : Measure X} {C b r : ℝ} {N : ℝ → ℕ}
    (hC : 0 ≤ C) (hb : 0 < b) (h : UniformWeightedEvent F x P C b r N)
    (I : Finset (Fin n)) (s : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (pop : HasNet (fun a g : F => popSq P (fun y => a.val y-g.val y)) (δ^2) (tower s)) :
    HereditaryDiscrepancyLE I (sampledRows F x)
      (auxConstant C * b * sampleBudget n I.card (tower s) N b δ r) := by
  intro S hs
  obtain ⟨e,signs,_,_⟩ := (h S s δ hδ pop 1 one_pos (fun _ => 1) (fun _ => 0)
    (fun _ => 0) (by simp) (by simp) (by simp)).1
  refine ⟨e,fun f hf => ?_⟩
  have hu := signs f hf
  simp only [mul_one, one_mul] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (sampleBudget_mono N b δ r (card_le_card hs))
    (by unfold auxConstant stageConstant; positivity))

end SomeBounds.Discrepancy
