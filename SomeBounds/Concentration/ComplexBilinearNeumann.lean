import Mathlib

/-!
# Complex bilinear Neumann chains

The phase is linear at **both** endpoints. The Hermitian structure is used for
norms and Cauchy–Schwarz, never to conjugate an endpoint of a single chain.

* `neumann_eq_bilin` evaluates the multilinear form in ordinary endpoint notation.
* `cancellation_ae` cancels every positive order.
* `rank_spanning_tree` controls one unweighted chain.
* `rank_neumann_ae` and `rank_truncated` are the rank-sum moment bounds.

The sample space carries the joint law of the independent subject pairs.
A phase seed may be the phase itself. Strong measurability and boundedness
of the data functions are bundled as `Regular`. Only the phase bound in
the almost-sure versions needs to hold off a null set.
-/
noncomputable section
open MeasureTheory ProbabilityTheory ComplexConjugate Finset
open scoped InnerProductSpace BigOperators

namespace ComplexBilinearNeumann

section Hilbert
variable {H : Type*} [NormedAddCommGroup H]

/-- A separate copy avoids inheriting the maximum norm of a product. -/
def Complexify (H : Type*) := H × H

instance : AddCommGroup (Complexify H) := inferInstanceAs (AddCommGroup (H × H))

omit [NormedAddCommGroup H] in
@[ext] theorem pair_ext {x y : Complexify H} (h : x.1 = y.1) (k : x.2 = y.2) : x = y :=
  Prod.ext h k

@[simp] theorem add_fst (x y : Complexify H) : (x + y).1 = x.1 + y.1 := rfl
@[simp] theorem add_snd (x y : Complexify H) : (x + y).2 = x.2 + y.2 := rfl
@[simp] theorem zero_fst : (0 : Complexify H).1 = 0 := rfl
@[simp] theorem zero_snd : (0 : Complexify H).2 = 0 := rfl

variable [InnerProductSpace ℝ H]

instance : SMul ℂ (Complexify H) where
  smul z x := (z.re • x.1 - z.im • x.2, z.re • x.2 + z.im • x.1)

@[simp] theorem smul_fst (z : ℂ) (x : Complexify H) :
    (z • x).1 = z.re • x.1 - z.im • x.2 := rfl
@[simp] theorem smul_snd (z : ℂ) (x : Complexify H) :
    (z • x).2 = z.re • x.2 + z.im • x.1 := rfl

instance : Module ℂ (Complexify H) where
  one_smul x := by ext <;> simp
  mul_smul z w x := by ext <;> simp [Complex.mul_re, Complex.mul_im] <;> module
  smul_zero z := by ext <;> simp
  smul_add z x y := by ext <;> simp <;> module
  add_smul z w x := by ext <;> simp <;> module
  zero_smul x := by ext <;> simp

def herm (x y : Complexify H) : ℂ :=
  ⟨⟪x.1, y.1⟫_ℝ + ⟪x.2, y.2⟫_ℝ, ⟪x.1, y.2⟫_ℝ - ⟪x.2, y.1⟫_ℝ⟩

@[instance_reducible] private def hilbertCore (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    InnerProductSpace.Core ℂ (Complexify H) where
  inner := herm
  conj_inner_symm x y := by
    apply Complex.ext <;> simp [herm, real_inner_comm y.1, real_inner_comm y.2]
  re_inner_nonneg x := by
    change 0 ≤ ⟪x.1, x.1⟫_ℝ + ⟪x.2, x.2⟫_ℝ
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    positivity
  add_left x y z := by
    apply Complex.ext <;> simp [herm, inner_add_left] <;> ring
  smul_left x y z := by
    apply Complex.ext <;> simp [herm, inner_sub_left, inner_add_left, real_inner_smul_left] <;> ring
  definite x h := by
    have hs : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = 0 := by
      simpa [herm, real_inner_self_eq_norm_sq] using congrArg Complex.re h
    apply pair_ext <;> rw [show (0 : Complexify H) = (0, 0) from rfl] <;>
      apply norm_eq_zero.mp <;> nlinarith [sq_nonneg ‖x.1‖, sq_nonneg ‖x.2‖]

instance : NormedAddCommGroup (Complexify H) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := hilbertCore H)

instance : InnerProductSpace ℂ (Complexify H) :=
  InnerProductSpace.ofCore (hilbertCore H).toCore

theorem norm_sq (x : Complexify H) : ‖x‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  change ⟪x.1, x.1⟫_ℝ + ⟪x.2, x.2⟫_ℝ = _
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

def ofReal (x : H) : Complexify H := (x, 0)

@[simp] theorem norm_ofReal (x : H) : ‖ofReal x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq]
  simp [ofReal]

/-- Complex bilinear extension of the real scalar product. -/
def bilin (x y : Complexify H) : ℂ :=
  ⟨⟪x.1, y.1⟫_ℝ - ⟪x.2, y.2⟫_ℝ, ⟪x.1, y.2⟫_ℝ + ⟪x.2, y.1⟫_ℝ⟩

theorem bilin_symm (x y : Complexify H) : bilin x y = bilin y x := by
  apply Complex.ext <;> simp [bilin, real_inner_comm x.1, real_inner_comm x.2, add_comm]

theorem bilin_add_left (x y w : Complexify H) : bilin (x + y) w = bilin x w + bilin y w := by
  apply Complex.ext <;> simp [bilin, inner_add_left] <;> ring

theorem bilin_add_right (x y w : Complexify H) : bilin x (y + w) = bilin x y + bilin x w := by
  rw [bilin_symm, bilin_add_left, bilin_symm y, bilin_symm w]

theorem bilin_smul_left (z : ℂ) (x y : Complexify H) : bilin (z • x) y = z * bilin x y := by
  apply Complex.ext <;> simp [bilin, inner_sub_left, inner_add_left, real_inner_smul_left] <;> ring

theorem bilin_smul_right (z : ℂ) (x y : Complexify H) : bilin x (z • y) = z * bilin x y := by
  rw [bilin_symm, bilin_smul_left, bilin_symm]

theorem norm_bilin_le (x y : Complexify H) : ‖bilin x y‖ ≤ ‖x‖ * ‖y‖ := by
  let u : Complexify H := (x.1, -x.2)
  have hu : ‖u‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq, norm_sq]
    simp [u]
  have he : bilin x y = ⟪u, y⟫_ℂ := by
    change bilin x y = herm u y
    simp [bilin, herm, u, inner_neg_left, sub_eq_add_neg]
  rw [he, ← hu]
  exact norm_inner_le_norm _ _

def bilinCLM : Complexify H →L[ℂ] Complexify H →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun x => { toFun := bilin x
                          map_add' := bilin_add_right x
                          map_smul' := fun z y => bilin_smul_right z x y }
      map_add' := fun x y => LinearMap.ext fun w => bilin_add_left x y w
      map_smul' := fun z x => LinearMap.ext fun y => bilin_smul_left z x y }
    1 (by intro x y; rw [one_mul]; exact norm_bilin_le x y)

private def opLin (T : H →L[ℝ] H) : Complexify H →ₗ[ℂ] Complexify H where
  toFun x := (T x.1, T x.2)
  map_add' x y := by apply pair_ext <;> simp <;> rfl
  map_smul' z x := by apply pair_ext <;> simp <;> rfl

private theorem op_bound (T : H →L[ℝ] H) (x : Complexify H) :
    ‖opLin T x‖ ≤ ‖T‖ * ‖x‖ := by
  apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
  rw [← sq, ← sq, norm_sq, mul_pow, norm_sq, mul_add]
  exact add_le_add (by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm x.1) _)
    (by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm x.2) _)

def complexifyOp (T : H →L[ℝ] H) : Complexify H →L[ℂ] Complexify H :=
  (opLin T).mkContinuous ‖T‖ (op_bound T)

theorem norm_complexifyOp (T : H →L[ℝ] H) : ‖complexifyOp T‖ = ‖T‖ := by
  refine le_antisymm ((complexifyOp T).opNorm_le_bound (norm_nonneg _) (op_bound T))
    (T.opNorm_le_bound (norm_nonneg (complexifyOp T)) fun x => ?_)
  have he : complexifyOp T (ofReal x) = ofReal (T x) := by
    change (T x, T 0) = (T x, 0)
    rw [map_zero]
  simpa [he] using (complexifyOp T).le_opNorm (ofReal x)

theorem bilin_transpose [CompleteSpace H] (T : H →L[ℝ] H) (x y : Complexify H) :
    bilin (complexifyOp T x) y = bilin x (complexifyOp (ContinuousLinearMap.adjoint T) y) := by
  change bilin (T x.1, T x.2) y = bilin x
    ((ContinuousLinearMap.adjoint T) y.1, (ContinuousLinearMap.adjoint T) y.2)
  simp [bilin, ContinuousLinearMap.adjoint_inner_right]

end Hilbert

/-- Bounded strongly measurable functions. Pointwise bounds can be enforced
by truncation on null sets before passing to the joint law. -/
structure Regular {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
    (f : α → V) : Prop where
  sm : StronglyMeasurable f
  bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C

namespace Regular
variable {α β V W : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup V] [NormedAddCommGroup W]
  {f g : α → V} {μ : Measure α}

theorem int [IsFiniteMeasure μ] (hf : Regular f) : Integrable f μ := by
  obtain ⟨C, _, h⟩ := hf.bd
  exact Integrable.of_bound hf.sm.aestronglyMeasurable C (.of_forall h)

theorem const (v : V) : Regular (fun _ : α => v) :=
  ⟨stronglyMeasurable_const, ‖v‖, norm_nonneg _, fun _ => le_rfl⟩

theorem comp (hf : Regular f) {u : β → α} (hu : Measurable u) :
    Regular (fun x => f (u x)) := by
  obtain ⟨C,hC,h⟩ := hf.bd
  exact ⟨hf.sm.comp_measurable hu, C, hC, fun x => h _⟩

theorem sub (hf : Regular f) (hg : Regular g) : Regular (fun x => f x - g x) := by
  obtain ⟨C,hC,h⟩ := hf.bd
  obtain ⟨D,hD,k⟩ := hg.bd
  exact ⟨hf.sm.sub hg.sm, C+D, add_nonneg hC hD,
    fun x => (norm_sub_le _ _).trans (add_le_add (h x) (k x))⟩

theorem smul [NormedSpace ℂ V] {z : α → ℂ} (hz : Regular z) (hf : Regular f) :
    Regular (fun x => z x • f x) := by
  obtain ⟨C,hC,h⟩ := hz.bd
  obtain ⟨D,hD,k⟩ := hf.bd
  exact ⟨hz.sm.smul hf.sm, C*D, mul_nonneg hC hD,
    fun x => by rw [norm_smul]; exact mul_le_mul (h x) (k x) (norm_nonneg _) hC⟩

theorem mul {u v : α → ℂ} (hu : Regular u) (hv : Regular v) :
    Regular (fun x => u x * v x) := hu.smul hv

theorem star {u : α → ℂ} (hu : Regular u) : Regular (fun x => conj (u x)) := by
  obtain ⟨C,hC,h⟩ := hu.bd
  exact ⟨Complex.continuous_conj.comp_stronglyMeasurable hu.sm, C, hC,
    fun x => by simpa using h x⟩

theorem sqNorm (hf : Regular f) : Regular (fun x => ‖f x‖ ^ 2) := by
  obtain ⟨C,_,h⟩ := hf.bd
  refine ⟨by simp only [sq]; exact hf.sm.norm.mul hf.sm.norm, C^2, sq_nonneg _, fun x => ?_⟩
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (h x) _

theorem ev [NormedSpace ℂ V] [NormedSpace ℂ W] {T : α → V →L[ℂ] W}
    (ht : Regular T) (hf : Regular f) : Regular (fun x => T x (f x)) := by
  obtain ⟨C,hC,h⟩ := ht.bd
  obtain ⟨D,hD,k⟩ := hf.bd
  refine ⟨?_, C*D, mul_nonneg hC hD, fun x =>
    ((T x).le_opNorm _).trans (mul_le_mul (h x) (k x) (norm_nonneg _) hC)⟩
  exact (show Continuous (fun p : (V →L[ℂ] W) × V => p.1 p.2) by fun_prop
    ).comp_stronglyMeasurable (ht.sm.prodMk hf.sm)

theorem multi {J : Type*} [Fintype J] [NormedSpace ℂ V]
    (Φ : ContinuousMultilinearMap ℂ (fun _ : J => V) ℂ)
    {u : J → α → V} (hu : ∀ r, Regular (u r)) :
    Regular (fun x => Φ (fun r => u r x)) := by
  choose C hC h using fun r => (hu r).bd
  classical
  have hs : StronglyMeasurable (fun x r => u r x) := by
    have he : (fun x r => u r x) = fun x => ∑ r, (fun s => if s = r then u r x else 0) := by
      funext x s
      simp
    rw [he]
    refine Finset.stronglyMeasurable_fun_sum _ fun r _ => ?_
    have hc : Continuous (fun v : V => fun s => if s = r then v else 0) := by
      apply continuous_pi
      intro s
      by_cases h : s = r <;> simp [h] <;> fun_prop
    exact hc.comp_stronglyMeasurable (hu r).sm
  refine ⟨Φ.cont.comp_stronglyMeasurable hs, ‖Φ‖ * ∏ r, C r,
    mul_nonneg (norm_nonneg _) (prod_nonneg fun r _ => hC r), fun x => ?_⟩
  · exact (Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun r _ => h r x) (norm_nonneg _))

end Regular

section Resampling
variable {I T V : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace T]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : Measure (I → T)} [IsProbabilityMeasure μ]

/-- A fresh copy of a single independent coordinate has the same joint law. -/
theorem refresh (hi : iIndepFun (fun i (x : I → T) => x i) μ) (i : I)
    {f : (I → T) → V} (hf : Regular f) :
    (∫ x, f x ∂μ) = ∫ x, ∫ y, f (Function.update x i (y i)) ∂μ ∂μ := by
  let S := univ.erase i
  let a : (I → T) → (↥S → T) := fun x j => x j
  let b : (I → T) → T := fun x => x i
  let c : (↥S → T) × T → I → T := fun p j =>
    if h : j = i then p.2 else p.1 ⟨j, by simp [S,h]⟩
  have ha : Measurable a := Measurable.of_eval fun j => measurable_pi_apply _
  have hb : Measurable b := measurable_pi_apply _
  have hc : Measurable c := by
    apply Measurable.of_eval
    intro j
    by_cases h : j = i
    · simp only [c, dite_eq_left h]; exact measurable_snd
    · simp only [c, dite_eq_right h]; exact (measurable_pi_apply _).comp measurable_fst
  have hi' : IndepFun a b μ := by
    have hh := hi.indepFun_finset S {i} (by simp [S]) (fun j => measurable_pi_apply j)
    exact hh.comp measurable_id (measurable_pi_apply ⟨i, by simp⟩)
  have eq : ∀ x y, c (a x, b y) = Function.update x i (y i) := by
    intro x y
    funext j
    by_cases h : j = i <;> simp [h, c, a, b]
  have hm := hi'.map_prod_eq_prod_map_map ha.aemeasurable hb.aemeasurable
  rw [Measure.map_prod_map _ _ ha hb] at hm
  have he := congrArg (fun ν => ∫ p, f (c p) ∂ν) hm
  have hprod : Measurable (Prod.map a b) := ha.prodMap hb
  rw [integral_map (ha.prodMk hb).aemeasurable (hf.comp hc).sm.aestronglyMeasurable,
    integral_map hprod.aemeasurable (hf.comp hc).sm.aestronglyMeasurable,
    integral_prod _ ((hf.comp hc).comp hprod).int] at he
  simpa only [Prod.map_apply, eq, Function.update_eq_self] using he

end Resampling

theorem zero_self_coupling {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {z g : Ω → ℂ} (hind : IndepFun z g μ) (hz : Measurable z) (hg : Integrable g μ)
    {k : ℕ} (hk : 2 ≤ k) (hm : ∀ l : ℕ, 2 ≤ l → (∫ x, z x ^ l ∂μ) = 0) :
    (∫ x, z x ^ k * g x ∂μ) = 0 := by
  have h : IndepFun (fun x => z x ^ k) g μ :=
    hind.comp (show Measurable (fun w : ℂ => w ^ k) by fun_prop) measurable_id
  rw [h.integral_fun_mul_eq_mul_integral (hz.pow_const k).aestronglyMeasurable
    hg.aestronglyMeasurable, hm k hk, zero_mul]

section Counting
variable {j n : ℕ}
abbrev Assign (j n : ℕ) := Fin j → Fin n
abbrev Mask (j : ℕ) := Fin j → Bool

def sites (f : Assign j n) := univ.image f
def both (f g : Assign j n) := sites f ∪ sites g
def freq (f : Assign j n) (i : Fin n) := (univ.filter fun r => f r = i).card
def active (f : Assign j n) (a : Mask j) := (univ.filter fun r => a r = true).image f
def lost (a : Mask j) := (univ.filter fun r => a r ≠ true).card
def hits (f : Assign j n) (a : Mask j) (i : Fin n) :=
  (univ.filter fun r => a r = true ∧ f r = i).card
def Paired (f g : Assign j n) := ∀ i ∈ both f g, 2 ≤ freq f i + freq g i

theorem freq_pos {f : Assign j n} {i : Fin n} : 0 < freq f i ↔ i ∈ sites f := by
  simp [freq, sites, card_pos, Finset.Nonempty]

theorem freq_one {f : Assign j n} {i : Fin n} (h : freq f i = 1) :
    ∃ r, f r = i ∧ ∀ s, s ≠ r → f s ≠ i := by
  obtain ⟨r,hr⟩ := Finset.card_eq_one.mp h
  have he (s) : f s = i ↔ s = r := by
    simpa using (show s ∈ univ.filter (fun t => f t = i) ↔ s ∈ ({r} : Finset _) by rw [hr])
  exact ⟨r, (he r).mpr rfl, fun s => mt (he s).mp⟩

theorem freq_sum (f : Assign j n) (s : Finset (Fin n)) (hs : sites f ⊆ s) :
    ∑ i ∈ s, freq f i = j := by
  have he : ∑ i ∈ s, freq f i = ∑ i, freq f i :=
    sum_subset (subset_univ s) fun i _ hi =>
      Nat.eq_zero_of_not_pos fun h => hi (hs (freq_pos.mp h))
  rw [he]
  simpa [freq] using (sum_fiberwise (univ : Finset (Fin j)) f (fun _ => (1 : ℕ)))

theorem Paired.card_le {f g : Assign j n} (h : Paired f g) : (both f g).card ≤ j := by
  have he := sum_le_sum (s := both f g) (fun i hi => h i hi)
  unfold both at he ⊢
  rw [sum_add_distrib, freq_sum f _ subset_union_left, freq_sum g _ subset_union_right,
      sum_const, smul_eq_mul] at he
  omega

/-- An index present in only the second active copy must either be killed by
its phase moment or have an inactive occurrence somewhere. -/
theorem cover {f g : Assign j n} {a b : Mask j} (hp : Paired f g)
    (hs : ∀ i, i ∉ active f a → hits g b i < 2) :
    (both f g).card ≤ (active f a).card + lost a + lost b := by
  let A := (univ.filter fun r => a r ≠ true).image f
  let B := (univ.filter fun r => b r ≠ true).image g
  have sub : both f g ⊆ active f a ∪ A ∪ B := by
    intro i hi
    by_contra hn
    simp only [mem_union, not_or] at hn
    have hf : freq f i = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro h
      obtain ⟨r,_,hr⟩ := mem_image.mp (freq_pos.mp h)
      by_cases e : a r = true
      · exact hn.1.1 (mem_image.mpr ⟨r, mem_filter.mpr ⟨mem_univ _,e⟩,hr⟩)
      · exact hn.1.2 (mem_image.mpr ⟨r, mem_filter.mpr ⟨mem_univ _,e⟩,hr⟩)
    have hg : freq g i ≤ hits g b i := by
      apply card_le_card
      intro r hr
      obtain ⟨hr,hg⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨hr, Classical.byContradiction fun e =>
        hn.2 (mem_image.mpr ⟨r, mem_filter.mpr ⟨hr,e⟩,hg⟩),hg⟩
    have := hp i hi
    have := hs i hn.1.1
    omega
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) card_image_le))

/-- Encode each pair of assignments by the two words on ℓ labels and
an ordered list of ℓ actual subjects. -/
theorem count_words (j n l : ℕ) :
    (univ.filter fun p : Assign j n × Assign j n => (both p.1 p.2).card = l).card ≤
      l ^ (2*j) * n ^ l := by
  let decode : (Assign j l × Assign j l) × Assign l n → Assign j n × Assign j n :=
    fun p => (p.2 ∘ p.1.1, p.2 ∘ p.1.2)
  have sub : (univ.filter fun p : Assign j n × Assign j n => (both p.1 p.2).card = l)
      ⊆ univ.image decode := by
    rintro ⟨f,g⟩ hp
    have e := (both f g).equivFinOfCardEq (mem_filter.mp hp).2
    let u (r) : ↥(both f g) := ⟨f r, mem_union_left _ (mem_image_of_mem _ (mem_univ r))⟩
    let v (r) : ↥(both f g) := ⟨g r, mem_union_right _ (mem_image_of_mem _ (mem_univ r))⟩
    refine mem_image.mpr ⟨((e ∘ u, e ∘ v), fun i => (e.symm i).val), mem_univ _, ?_⟩
    apply Prod.ext <;> funext r <;> simp [decode,u,v]
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  simp [Assign, two_mul, pow_add]

end Counting

abbrev Sample (n : ℕ) (D P : Type*) := Fin n → D × P
abbrev Form (j : ℕ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] :=
  ContinuousMultilinearMap ℂ (fun _ : Fin j => V) ℂ

/-- Work on the joint law. Coordinates are independent pairs, with independent
data and phase seed within each pair. Marginals need not be identical. -/
structure Phases {n : ℕ} {D P : Type*} [MeasurableSpace D] [MeasurableSpace P]
    (μ : Measure (Sample n D P)) (z : P → ℂ) : Prop where
  ind : iIndepFun (fun i (x : Sample n D P) => x i) μ
  sep : ∀ i, IndepFun (fun x => (x i).2) (fun x => (x i).1) μ
  reg : Regular z
  one : ∀ i, (∫ x, z (x i).2 ∂μ) = 1
  vanish : ∀ i k, 2 ≤ k → (∫ x, z (x i).2 ^ (k : ℕ) ∂μ) = 0

section Expansion
variable {D P V : Type*} [MeasurableSpace D] [MeasurableSpace P]
  [NormedAddCommGroup V] [NormedSpace ℂ V] {n j : ℕ}
  {μ : Measure (Sample n D P)} [IsProbabilityMeasure μ]
  {z : P → ℂ} {A : Fin j → D → V} {m : Fin j → V}
  {Φ : Form j V} {f g : Assign j n} {a b : Mask j}

def slot (z : P → ℂ) (A : Fin j → D → V) (m : Fin j → V)
    (a : Mask j) (r : Fin j) (u : D × P) : V :=
  if a r then z u.2 • A r u.1 else -m r

def centered (z : P → ℂ) (A : Fin j → D → V) (m : Fin j → V)
    (r : Fin j) (u : D × P) : V := z u.2 • A r u.1 - m r

def word (Φ : Form j V) (U : Fin j → D × P → V) (f : Assign j n)
    (x : Sample n D P) : ℂ := Φ (fun r => U r (x (f r)))

/-- Apply a holomorphic multilinear form to the centered empirical averages. -/
def neumann (Φ : Form j V) (z : P → ℂ) (A : Fin j → D → V) (m : Fin j → V)
    (x : Sample n D P) : ℂ :=
  Φ (fun r => (n : ℂ)⁻¹ • ∑ i, centered z A m r (x i))

omit [MeasurableSpace D] [MeasurableSpace P] in
theorem expand_word (Φ : Form j V) (z : P → ℂ) (A : Fin j → D → V) (m : Fin j → V)
    (f : Assign j n) (x : Sample n D P) :
    word Φ (centered z A m) f x = ∑ a, word Φ (slot z A m a) f x := by
  simpa [word, centered, slot, Fintype.sum_bool, sub_eq_add_neg] using
    Φ.map_sum (α := fun _ => Bool)
      (fun r t => if t then z (x (f r)).2 • A r (x (f r)).1 else -m r)

omit [MeasurableSpace D] [MeasurableSpace P] in
theorem expand_neumann (Φ : Form j V) (z : P → ℂ) (A : Fin j → D → V) (m : Fin j → V)
    (x : Sample n D P) :
    neumann Φ z A m x = (n : ℂ)⁻¹ ^ j * ∑ f, word Φ (centered z A m) f x := by
  unfold neumann
  rw [Φ.map_smul_univ (fun _ => (n : ℂ)⁻¹) (fun r => ∑ i, centered z A m r (x i)),
    Φ.map_sum (α := fun _ => Fin n) (fun r i => centered z A m r (x i))]
  simp [word]

theorem reg_slot (hz : Regular z) (hA : ∀ r, Regular (A r)) (a : Mask j) (r : Fin j) :
    Regular (slot z A m a r) := by
  unfold slot
  by_cases h : a r = true
  · simp only [ite_eq_left h]
    exact (hz.comp measurable_snd).smul ((hA r).comp measurable_fst)
  · simp only [ite_eq_right h]
    exact .const _

theorem reg_center (hz : Regular z) (hA : ∀ r, Regular (A r)) (r : Fin j) :
    Regular (centered z A m r) :=
  ((hz.comp measurable_snd).smul ((hA r).comp measurable_fst)).sub (.const _)

theorem reg_word {U : Fin j → D × P → V} (hU : ∀ r, Regular (U r)) (Φ : Form j V)
    (f : Assign j n) : Regular (word Φ U f) :=
  Regular.multi Φ (u := fun r (x : Sample n D P) => U r (x (f r))) fun r =>
    (hU r).comp (measurable_pi_apply _)

variable [NormedSpace ℝ V]

omit [IsProbabilityMeasure μ] in
theorem weighted_mean (hz : Phases μ z) (hA : ∀ r, Regular (A r)) (r : Fin j) (i : Fin n) :
    (∫ x, z (x i).2 • A r (x i).1 ∂μ) = ∫ x, A r (x i).1 ∂μ := by
  rw [(hz.sep i).integral_fun_comp_smul_comp
    (measurable_pi_apply i).snd.aemeasurable (measurable_pi_apply i).fst.aemeasurable
    hz.reg.sm.aestronglyMeasurable (hA r).sm.aestronglyMeasurable, hz.one, one_smul]

variable [CompleteSpace V]

theorem centered_mean (hz : Phases μ z) (hA : ∀ r, Regular (A r))
    (hm : ∀ r i, (∫ x, A r (x i).1 ∂μ) = m r) (r : Fin j) (i : Fin n) :
    (∫ x, centered z A m r (x i) ∂μ) = 0 := by
  have h : Regular (fun x : Sample n D P => z (x i).2 • A r (x i).1) :=
    (hz.reg.comp (measurable_pi_apply i).snd).smul ((hA r).comp (measurable_pi_apply i).fst)
  simp only [centered, integral_sub h.int (integrable_const _), weighted_mean hz hA, hm,
    integral_const, probReal_univ, one_smul, sub_self]

/-- Peel a single centered occurrence, leaving every other factor fixed. -/
theorem single_zero (hi : iIndepFun (fun i (x : Sample n D P) => x i) μ)
    {U : Fin j → D × P → V} (hU : ∀ r, Regular (U r)) (Φ : Form j V)
    {i : Fin n} {r : Fin j} (hr : f r = i)
    (hs : ∀ s, s ≠ r → f s = i → ∀ u v, U s u = U s v)
    (h0 : (∫ x, U r (x i) ∂μ) = 0)
    {G : Sample n D P → ℂ} (hG : Regular G)
    (hc : ∀ x u, G (Function.update x i u) = G x) :
    (∫ x, word Φ U f x * G x ∂μ) = 0 := by
  rw [refresh hi i ((reg_word hU Φ f).mul hG)]
  suffices hh : ∀ x : Sample n D P, (∫ y, word Φ U f (Function.update x i (y i)) *
      G (Function.update x i (y i)) ∂μ) = 0 by simp only [hh, integral_zero]
  intro x
  let L := Φ.toContinuousLinearMap (fun s => U s (x (f s))) r
  have he (y : Sample n D P) : word Φ U f (Function.update x i (y i)) = L (U r (y i)) := by
    change Φ _ = Φ (Function.update (fun s => U s (x (f s))) r (U r (y i)))
    congr 1
    funext s
    by_cases e : s = r
    · simp [e,hr]
    rw [Function.update_of_ne e]
    by_cases d : f s = i
    · exact hs s e d _ _
    · rw [Function.update_of_ne d]
  have hint : Integrable (fun y => U r (y i)) μ :=
    ((hU r).comp (u := fun y : Sample n D P => y i) (measurable_pi_apply i)).int
  simp only [he, hc, integral_mul_const, L.integral_comp_comm hint, h0, map_zero, zero_mul]

theorem singleton_zero (hz : Phases μ z) (hA : ∀ r, Regular (A r))
    (hm : ∀ r i, (∫ x, A r (x i).1 ∂μ) = m r) (Φ : Form j V)
    {i : Fin n} (hf : freq f i = 1) (hg : freq g i = 0) :
    (∫ x, word Φ (centered z A m) f x * conj (word Φ (centered z A m) g x) ∂μ) = 0 := by
  obtain ⟨r, hr, hs⟩ := freq_one hf
  apply single_zero hz.ind (reg_center hz.reg hA) Φ hr
    (fun s h e => (hs s h e).elim) (centered_mean hz hA hm r i)
    (reg_word (reg_center hz.reg hA) Φ g).star
  intro x u
  have h (s) : g s ≠ i := fun e => (Nat.ne_of_gt
    (freq_pos.mpr (mem_image.mpr ⟨s,mem_univ _,e⟩ : i ∈ sites g))) hg
  simp only [word, Function.update_of_ne (h _)]

end Expansion

section Cancellation
variable {D P V : Type*} [MeasurableSpace D] [MeasurableSpace P]
  [NormedAddCommGroup V] [NormedSpace ℂ V] {n j : ℕ}
  {μ : Measure (Sample n D P)} [IsProbabilityMeasure μ]
  {z : P → ℂ} {A : Fin j → D → V} {m : Fin j → V}
  {Φ : Form j V} {f g : Assign j n} {a b : Mask j}

def stripped (z : P → ℂ) (A : Fin j → D → V) (m : Fin j → V) (a : Mask j)
    (f : Assign j n) (i : Fin n) (r : Fin j) (u : D × P) :=
  if a r = true ∧ f r = i then A r u.1 else slot z A m a r u

omit [MeasurableSpace D] [MeasurableSpace P] in
theorem inactive_update (Φ : Form j V) (z : P → ℂ) (A : Fin j → D → V) (m : Fin j → V)
    {i : Fin n} (h : i ∉ active f a) (x : Sample n D P) (u : D × P) :
    word Φ (slot z A m a) f (Function.update x i u) = word Φ (slot z A m a) f x := by
  unfold word
  congr 1
  funext r
  by_cases e : f r = i
  · have hn : a r ≠ true := fun k => h (mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,k⟩,e⟩)
    simp [slot,hn]
  · rw [Function.update_of_ne e]

omit [MeasurableSpace D] [MeasurableSpace P] in
theorem extract_phase (Φ : Form j V) (z : P → ℂ) (A : Fin j → D → V) (m : Fin j → V)
    (a : Mask j) (f : Assign j n) (i : Fin n) (x : Sample n D P) (d : D) (p : P) :
    word Φ (slot z A m a) f (Function.update x i (d,p)) =
    z p ^ hits f a i * word Φ (stripped z A m a f i) f (Function.update x i (d,(x i).2)) := by
  let c (r) := if a r = true ∧ f r = i then z p else 1
  have he : (∏ r, c r) = z p ^ hits f a i := by simp [c,prod_ite,hits]
  unfold word
  rw [← he, ← smul_eq_mul, ← Φ.map_smul_univ]
  congr 1
  funext r
  by_cases e : f r = i
  · cases ha : a r <;> simp [stripped, c, slot, ha, e]
  · simp [stripped, c, e]

/-- Every active occurrence contributes the same (unconjugated) phase.
The other copy is allowed to depend on every subject except this one. -/
theorem repeated_zero (hz : Phases μ z) (hA : ∀ r, Regular (A r))
    (Φ : Form j V) (m : Fin j → V) {i : Fin n} (hk : 2 ≤ hits f a i)
    {G : Sample n D P → ℂ} (hG : Regular G)
    (hc : ∀ x u, G (Function.update x i u) = G x) :
    (∫ x, word Φ (slot z A m a) f x * G x ∂μ) = 0 := by
  rw [refresh hz.ind i ((reg_word (reg_slot hz.reg hA a) Φ f).mul hG)]
  apply integral_eq_zero_of_ae
  refine .of_forall fun x => ?_
  let U := stripped z A m a f i
  let K (d : D) := word Φ U f (Function.update x i (d,(x i).2))
  have hu : ∀ r, Regular (U r) := by
    intro r
    unfold U stripped
    by_cases e : a r = true ∧ f r = i
    · simp only [ite_eq_left e]
      exact (hA r).comp measurable_fst
    · simp only [ite_eq_right e]
      exact reg_slot hz.reg hA a r
  have hK : Regular K := by
    apply (reg_word hu Φ f).comp
    apply Measurable.of_eval
    intro l
    by_cases e : l = i
    · simp only [e, Function.update_self]; fun_prop
    · simp only [Function.update_of_ne e]; exact measurable_const
  have h0 : (∫ y, z (y i).2 ^ hits f a i * K (y i).1 ∂μ) = 0 := by
    rw [(hz.sep i).integral_fun_comp_mul_comp
    (measurable_pi_apply i).snd.aemeasurable (measurable_pi_apply i).fst.aemeasurable
      (f := fun p => z p ^ hits f a i)
      (hz.reg.sm.measurable.pow_const _).aestronglyMeasurable hK.sm.aestronglyMeasurable,
      hz.vanish i _ hk, zero_mul]
  have he (y : Sample n D P) : word Φ (slot z A m a) f (Function.update x i (y i)) =
      z (y i).2 ^ hits f a i * K (y i).1 := extract_phase Φ z A m a f i x _ _
  simp only [he,hc,integral_mul_const,h0,zero_mul,Pi.zero_apply]

variable [NormedSpace ℝ V] [CompleteSpace V]

theorem mask_zero (hz : Phases μ z) (hA : ∀ r, Regular (A r))
    (hm : ∀ r i, (∫ x, A r (x i).1 ∂μ) = m r) (Φ : Form j V)
    {r : Fin j} (hr : m r = 0) (a : Mask j) (f : Assign j n) :
    (∫ x, word Φ (slot z A m a) f x ∂μ) = 0 := by
  by_cases ha : a r = true
  · by_cases hk : 2 ≤ hits f a (f r)
    · simpa using repeated_zero hz hA Φ m hk (Regular.const 1) (fun _ _ => rfl)
    have hs : ∀ s, s ≠ r → f s = f r → ∀ u v, slot z A m a s u = slot z A m a s v := by
      intro s h e u v
      have hn : a s ≠ true := by
        intro hh
        have hu := Finset.card_le_one.mp (show hits f a (f r) ≤ 1 by omega)
        exact h (hu s (mem_filter.mpr ⟨mem_univ _,hh,e⟩) r
          (mem_filter.mpr ⟨mem_univ _,ha,rfl⟩))
      simp [slot,hn]
    have h0 : (∫ x, slot z A m a r (x (f r)) ∂μ) = 0 := by
      simp only [slot, ha, ite_true, weighted_mean hz hA, hm,hr]
    simpa using single_zero (f := f) hz.ind (reg_slot hz.reg hA a) Φ rfl hs h0
      (Regular.const 1) (fun _ _ => rfl)
  · apply integral_eq_zero_of_ae
    exact .of_forall fun x => Φ.map_coord_zero r (by simp [slot,ha,hr])

/-- Exact cancellation at every positive order, for *any* continuous complex
multilinear form with one centered population slot. -/
theorem all_orders_cancellation (hz : Phases μ z) (hA : ∀ r, Regular (A r))
    (hm : ∀ r i, (∫ x, A r (x i).1 ∂μ) = m r) (Φ : Form j V)
    {r : Fin j} (hr : m r = 0) :
    (∫ x, neumann Φ z A m x ∂μ) = 0 := by
  have hw (f : Assign j n) : (∫ x, word Φ (centered z A m) f x ∂μ) = 0 := by
    simp only [expand_word]
    rw [integral_finsetSum _ (fun a _ => (reg_word (reg_slot hz.reg hA a) Φ f).int)]
    exact sum_eq_zero fun a _ => mask_zero hz hA hm Φ hr a f
  simp only [expand_neumann, integral_const_mul]
  rw [integral_finsetSum _ (fun f _ => (reg_word (reg_center hz.reg hA) Φ f).int)]
  simp [hw]
end Cancellation

abbrev Op (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] := E →L[ℂ] E

section Tree
variable {D P E : Type*} [MeasurableSpace D] [MeasurableSpace P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] {n j : ℕ}
  {μ : Measure (Sample n D P)} [IsProbabilityMeasure μ]
  {z : P → ℂ} {A : Fin j → D → Op E} {m : Fin j → Op E}
  {f g : Assign j n} {a b : Mask j} {L : ℝ} {B : Fin j → ℝ}

/-- Per-position squared-norm budgets. A fresh subject saves one leverage
factor and a population operator saves two. The left endpoint has a
smaller budget than a two-vector operator. -/
structure Budget (μ : Measure (Sample n D P)) (z : P → ℂ)
    (A : Fin j → D → Op E) (m : Fin j → Op E) (L : ℝ) (B : Fin j → ℝ) : Prop where
  pos : ∀ r, 0 ≤ B r
  reg : ∀ r, Regular (A r)
  worst : ∀ r d p y, ‖(z p • A r d) y‖ ^ 2 ≤ B r * ‖y‖ ^ 2
  fresh : ∀ r i y, L * (∫ x, ‖(z (x i).2 • A r (x i).1) y‖ ^ 2 ∂μ) ≤ B r * ‖y‖ ^ 2
  mean : ∀ r y, L ^ 2 * ‖m r y‖ ^ 2 ≤ B r * ‖y‖ ^ 2

def used (f : Assign j n) (a : Mask j) (s : Finset (Fin j)) :=
  (s.filter fun r => a r = true).image f

def saving (f : Assign j n) (a : Mask j) (s : Finset (Fin j)) :=
  (used f a s).card + 2 * (s.filter fun r => a r ≠ true).card

def gain (f : Assign j n) (a : Mask j) (r : Fin j) (s : Finset (Fin j)) : ℕ :=
  if a r then if f r ∈ used f a s then 0 else 1 else 2

theorem saving_insert {r : Fin j} {s : Finset (Fin j)} (h : r ∉ s) :
    saving f a (insert r s) = gain f a r s + saving f a s := by
  unfold saving gain used
  by_cases e : a r = true
  · simp only [filter_insert, ite_eq_left e, ite_eq_right (not_not.mpr e), image_insert]
    split_ifs with hh
    · rw [insert_eq_of_mem hh]; omega
    · rw [card_insert_of_notMem hh]; omega
  · have hn : r ∉ s.filter (fun i => a i ≠ true) := by simp [h]
    simp only [filter_insert, ite_eq_right e, ite_eq_left e, card_insert_of_notMem hn]
    omega

def tailVec (z : P → ℂ) (A : Fin j → D → Op E) (m : Fin j → Op E)
    (f : Assign j n) (a : Mask j) (v : E) (l : List (Fin j)) (x : Sample n D P) : E :=
  (l.map (fun r => slot z A m a r (x (f r)))).prod v

omit [MeasurableSpace D] [MeasurableSpace P] in
theorem tail_cons (r : Fin j) (l : List (Fin j)) (x : Sample n D P) (v : E) :
    tailVec z A m f a v (r :: l) x =
      slot z A m a r (x (f r)) (tailVec z A m f a v l x) := rfl

theorem reg_tail (hz : Regular z) (hA : ∀ r, Regular (A r)) (m : Fin j → Op E)
    (f : Assign j n) (a : Mask j) (v : E) (l : List (Fin j)) :
    Regular (tailVec z A m f a v l) := by
  induction l with
  | nil => exact Regular.const v
  | cons r l ih =>
    exact ((reg_slot hz hA (m := m) a r).comp (u := fun x : Sample n D P => x (f r))
      (measurable_pi_apply _)).ev ih

omit [MeasurableSpace D] [MeasurableSpace P] in
theorem tail_update {i : Fin n} {l : List (Fin j)} (h : i ∉ used f a l.toFinset)
    (x : Sample n D P) (u : D × P) (v : E) :
    tailVec z A m f a v l (Function.update x i u) = tailVec z A m f a v l x := by
  unfold tailVec
  have he : l.map (fun r => slot z A m a r (Function.update x i u (f r))) =
      l.map (fun r => slot z A m a r (x (f r))) := by
    apply List.map_congr_left
    intro r hr
    by_cases e : f r = i
    · have ha : a r ≠ true := fun ha => h
        (mem_image.mpr ⟨r,mem_filter.mpr ⟨List.mem_toFinset.mpr hr,ha⟩,e⟩)
      simp [slot,ha]
    · rw [Function.update_of_ne e]
  rw [he]

theorem peel (hi : iIndepFun (fun i (x : Sample n D P) => x i) μ)
    (hz : Regular z) (hb : Budget μ z A m L B) (hL : 1 ≤ L)
    (f : Assign j n) (a : Mask j) (r : Fin j) (v : E) (l : List (Fin j)) :
    L ^ gain f a r l.toFinset * (∫ x, ‖tailVec z A m f a v (r :: l) x‖^2 ∂μ) ≤
      B r * (∫ x, ‖tailVec z A m f a v l x‖^2 ∂μ) := by
  have hR := (reg_tail hz hb.reg m f a v l).sqNorm
  have hS := (reg_tail hz hb.reg m f a v (r :: l)).sqNorm
  have h0 : 0 ≤ L := by linarith
  by_cases ha : a r = true
  · by_cases e : f r ∈ used f a l.toFinset
    · simp only [gain, ha, e, ↓reduceIte, pow_zero, one_mul]
      rw [← integral_const_mul]
      apply integral_mono hS.int (hR.int.const_mul _)
      intro x
      simp only [tail_cons,slot,ha,↓reduceIte]
      exact hb.worst r _ _ _
    · simp only [gain, ha, e, ↓reduceIte, pow_one]
      rw [refresh hi (f r) hS, ← integral_const_mul, ← integral_const_mul]
      apply integral_mono_of_nonneg _ (hR.int.const_mul _)
      · refine .of_forall fun x => ?_
        simp only [tail_cons,slot,ha,↓reduceIte, Function.update_self, tail_update e]
        exact hb.fresh r _ _
      · exact .of_forall fun x => mul_nonneg h0 (integral_nonneg fun _ => sq_nonneg _)
  · simp only [gain, ite_eq_right ha]
    rw [← integral_const_mul, ← integral_const_mul]
    apply integral_mono (hS.int.const_mul _) (hR.int.const_mul _)
    intro x
    simp only [tail_cons, slot, ite_eq_right ha, neg_apply, norm_neg]
    exact hb.mean r _

/-- Last occurrences are the tree edges. Peeling from the left means that
only the suffix needs to be independent of the removed subject. -/
theorem tree_aux (hi : iIndepFun (fun i (x : Sample n D P) => x i) μ)
    (hz : Regular z) (hb : Budget μ z A m L B) (hL : 1 ≤ L)
    (f : Assign j n) (a : Mask j) {v : E} (hv : ‖v‖ ≤ 1)
    {l : List (Fin j)} (hl : l.Nodup) :
    L ^ saving f a l.toFinset * (∫ x, ‖tailVec z A m f a v l x‖^2 ∂μ) ≤
      ∏ r ∈ l.toFinset, B r := by
  induction l with
  | nil =>
    have hv' : ‖v‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hv
    simpa [saving, used, tailVec] using hv'
  | cons r l ih =>
    obtain ⟨hr,hl⟩ := List.nodup_cons.mp hl
    have hn : r ∉ l.toFinset := by simpa
    rw [List.toFinset_cons, saving_insert hn, pow_add, prod_insert hn, mul_right_comm]
    refine (mul_le_mul_of_nonneg_right (peel hi hz hb hL f a r v l)
      (pow_nonneg (by linarith) _)).trans ?_
    rw [mul_assoc, mul_comm _ (L ^ _)]
    exact mul_le_mul_of_nonneg_left (ih hl) (hb.pos r)

/-- Scalar readout of an ordered product. Rank-one endpoints encode a
bilinear chain with a fixed unit input and output. -/
def chain (j : ℕ) (v : E) (p : E →L[ℂ] ℂ) : Form j (Op E) :=
  (p.comp (ContinuousLinearMap.apply ℂ E v)).compContinuousMultilinearMap
    (ContinuousMultilinearMap.mkPiAlgebraFin ℂ j (Op E))

theorem tree (hi : iIndepFun (fun i (x : Sample n D P) => x i) μ)
    (hz : Regular z) (hb : Budget μ z A m L B) (hL : 1 ≤ L)
    (f : Assign j n) (a : Mask j) {v : E} (hv : ‖v‖ ≤ 1)
    {p : E →L[ℂ] ℂ} (hp : ‖p‖ ≤ 1) :
    L ^ ((active f a).card + 2 * lost a) *
      (∫ x, ‖word (chain j v p) (slot z A m a) f x‖^2 ∂μ) ≤ ∏ r, B r := by
  let l := List.ofFn (id : Fin j → Fin j)
  have hl : l.Nodup := List.nodup_ofFn.mpr Function.injective_id
  have hu : l.toFinset = univ := by ext; simp [l,List.mem_ofFn]
  have he := tree_aux hi hz hb hL f a hv hl
  rw [hu] at he
  apply le_trans _ he
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
  apply integral_mono (reg_word (reg_slot hz hb.reg a) _ _).sqNorm.int
    (reg_tail hz hb.reg m f a v l).sqNorm.int
  intro x
  have hw : word (chain j v p) (slot z A m a) f x = p (tailVec z A m f a v l x) := by
    simp [word, chain,tailVec,l,List.map_ofFn]
  simp only [hw]
  exact pow_le_pow_left₀ (norm_nonneg _) ((p.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hp)) _

end Tree

section Quadratic
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {u v : Ω → ℂ}

def cross (μ : Measure Ω) (u v : Ω → ℂ) := ∫ x, u x * conj (v x) ∂μ

theorem cross_symm (μ : Measure Ω) (u v : Ω → ℂ) :
    cross μ u v = conj (cross μ v u) := by
  simp [cross, ← integral_conj, mul_comm]

theorem norm_cross_self (μ : Measure Ω) (u : Ω → ℂ) :
    ‖cross μ u u‖ = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  have he (x) : u x * conj (u x) = ((‖u x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [cross, he, integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)

theorem cross_cs (hu : Regular u) (hv : Regular v) :
    ‖cross μ u v‖ ≤ Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖v x‖ ^ 2 ∂μ) := by
  refine (norm_integral_le_integral_norm _).trans ?_
  have aux (w : Ω → ℂ) (hw : Regular w) : MemLp (fun x => ‖w x‖) (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    exact (memLp_two_iff_integrable_sq hw.sm.norm.aestronglyMeasurable).mpr hw.sqNorm.int
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall fun x => norm_nonneg (u x)) (.of_forall fun x => norm_nonneg (v x))
    (aux u hu) (aux v hv)
  simpa [norm_mul, Real.sqrt_eq_rpow] using hh

theorem cross_scaled {L C : ℝ} {s t l : ℕ} (hL : 1 ≤ L)
    (hu : Regular u) (hv : Regular v)
    (hs : L ^ s * (∫ x, ‖u x‖ ^ 2 ∂μ) ≤ C)
    (ht : L ^ t * (∫ x, ‖v x‖ ^ 2 ∂μ) ≤ C) (hk : 2*l ≤ s+t) :
    L ^ l * ‖cross μ u v‖ ≤ C := by
  have hL0 : 0 ≤ L := by linarith
  have hU : 0 ≤ ∫ x, ‖u x‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hV : 0 ≤ ∫ x, ‖v x‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hC := (mul_nonneg (pow_nonneg hL0 _) hU).trans hs
  apply (sq_le_sq₀ (by positivity) hC).mp
  rw [mul_pow, ← pow_mul, mul_comm l]
  have hc := pow_le_pow_left₀ (norm_nonneg _) (cross_cs (μ := μ) hu hv) 2
  rw [mul_pow, Real.sq_sqrt hU, Real.sq_sqrt hV] at hc
  refine (mul_le_mul (pow_le_pow_right₀ hL hk) hc (sq_nonneg _) (by positivity)).trans ?_
  rw [pow_add, mul_mul_mul_comm, sq C]
  exact mul_le_mul hs ht (mul_nonneg (pow_nonneg hL0 _) hV) hC

theorem reg_sum {V : Type*} [NormedAddCommGroup V] {I : Type*} [Fintype I]
    {w : I → Ω → V} (h : ∀ i, Regular (w i)) :
    Regular (fun x => ∑ i, w i x) := by
  choose C hC h' using fun i => (h i).bd
  exact ⟨stronglyMeasurable_fun_sum _ fun i _ => (h i).sm, ∑ i, C i,
    sum_nonneg fun i _ => hC i, fun x => (norm_sum_le _ _).trans (sum_le_sum fun i _ => h' i x)⟩

theorem cross_sum {I : Type*} [Fintype I] {U V : I → Ω → ℂ}
    (hU : ∀ i, Regular (U i)) (hV : ∀ i, Regular (V i)) :
    cross μ (fun x => ∑ i, U i x) (fun x => ∑ i, V i x) =
      ∑ p : I × I, cross μ (U p.1) (V p.2) := by
  simp only [cross, map_sum, sum_mul, Fintype.sum_prod_type]
  simp only [mul_sum]
  rw [integral_finsetSum _ (fun i _ => (reg_sum
    (w := fun k x => U i x * conj (V k x)) (fun k => (hU i).mul (hV k).star)).int)]
  exact sum_congr rfl fun i _ => integral_finsetSum _
    fun k _ => ((hU i).mul (hV k).star).int

theorem cross_const (μ : Measure Ω) (u v : Ω → ℂ) (c : ℂ) :
    cross μ (fun x => c * u x) (fun x => c * v x) = c * conj c * cross μ u v := by
  unfold cross
  simp only [map_mul, mul_mul_mul_comm c _ (conj c), integral_const_mul]

end Quadratic

section PairBound
variable {D P E : Type*} [MeasurableSpace D] [MeasurableSpace P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] {n j : ℕ}
  {μ : Measure (Sample n D P)} [IsProbabilityMeasure μ]
  {z : P → ℂ} {A : Fin j → D → Op E} {m : Fin j → Op E}
  {f g : Assign j n} {a b : Mask j} {L : ℝ} {B : Fin j → ℝ}

theorem Paired.swap {f g : Assign j n} (h : Paired f g) : Paired g f := by
  intro i hi
  rw [add_comm]
  exact h i (by simpa only [both, union_comm] using hi)

theorem mask_cross (hz : Phases μ z) (hb : Budget μ z A m L B) (hL : 1 ≤ L)
    (hfg : Paired f g) (a b : Mask j) {v : E} (hv : ‖v‖ ≤ 1)
    {p : E →L[ℂ] ℂ} (hp : ‖p‖ ≤ 1) :
    L ^ (both f g).card *
      ‖cross μ (word (chain j v p) (slot z A m a) f)
        (word (chain j v p) (slot z A m b) g)‖ ≤ ∏ r, B r := by
  have hB : 0 ≤ ∏ r, B r := prod_nonneg fun r _ => hb.pos r
  have kill {s t : Assign j n} {c d : Mask j}
      (h : ¬ ∀ i, i ∉ active s c → hits t d i < 2) :
      cross μ (word (chain j v p) (slot z A m d) t) (word (chain j v p) (slot z A m c) s) = 0 := by
    push Not at h
    obtain ⟨i,hi,hk⟩ := h
    exact repeated_zero hz hb.reg _ _ hk (reg_word (reg_slot hz.reg hb.reg c) _ s).star
      fun x u => congrArg conj (inactive_update _ _ _ _ hi x u)
  by_cases h₁ : ∀ i, i ∉ active f a → hits g b i < 2
  · by_cases h₂ : ∀ i, i ∉ active g b → hits f a i < 2
    · refine cross_scaled hL (reg_word (reg_slot hz.reg hb.reg a) _ _)
        (reg_word (reg_slot hz.reg hb.reg b) _ _) (tree hz.ind hz.reg hb hL f a hv hp)
        (tree hz.ind hz.reg hb hL g b hv hp) ?_
      have hi := cover hfg h₁
      have hj := cover hfg.swap h₂
      rw [show both g f = both f g from union_comm _ _] at hj
      omega
    · rw [kill h₂, norm_zero, mul_zero]; exact hB
  · rw [cross_symm, kill h₁, map_zero, norm_zero, mul_zero]; exact hB

theorem paired_cross (hz : Phases μ z) (hb : Budget μ z A m L B) (hL : 1 ≤ L)
    (hfg : Paired f g) {v : E} (hv : ‖v‖ ≤ 1)
    {p : E →L[ℂ] ℂ} (hp : ‖p‖ ≤ 1) :
    L ^ (both f g).card *
      ‖cross μ (word (chain j v p) (centered z A m) f)
        (word (chain j v p) (centered z A m) g)‖ ≤ (2 : ℝ) ^ (2*j) * ∏ r, B r := by
  let W (s : Assign j n) (a : Mask j) := word (chain j v p) (slot z A m a) s
  have hw (s : Assign j n) : word (chain j v p) (centered z A m) s =
      fun x => ∑ a, W s a x := funext fun x => expand_word _ _ _ _ _ _
  have hW (s a) : Regular (W s a) := reg_word (reg_slot hz.reg hb.reg a) _ _
  rw [hw f, hw g, cross_sum (hW f) (hW g)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (by linarith) _)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (s := univ) (fun t _ => mask_cross hz hb hL hfg t.1 t.2 hv hp)).trans ?_
  simp [Mask, two_mul, pow_add]

theorem unpaired_zero [NormedSpace ℝ (Op E)] [CompleteSpace (Op E)]
    (hz : Phases μ z) (hA : ∀ r, Regular (A r))
    (hm : ∀ r i, (∫ x, A r (x i).1 ∂μ) = m r) (Φ : Form j (Op E))
    (hfg : ¬ Paired f g) :
    cross μ (word Φ (centered z A m) f) (word Φ (centered z A m) g) = 0 := by
  unfold Paired at hfg
  push Not at hfg
  obtain ⟨i,hi,hl⟩ := hfg
  rcases mem_union.mp hi with h | h
  · have := freq_pos.mpr h
    exact singleton_zero hz hA hm Φ (i := i) (by omega) (by omega)
  · have := freq_pos.mpr h
    rw [cross_symm, show cross μ (word Φ (centered z A m) g)
      (word Φ (centered z A m) f) = 0 from
      singleton_zero hz hA hm Φ (i := i) (by omega) (by omega), map_zero]

end PairBound

section SumBound
theorem count_sum {j n : ℕ} {L C : ℝ} (hL : 1 ≤ L) (hn : L ≤ n) (hC : 0 ≤ C)
    (w : Assign j n × Assign j n → ℂ)
    (h0 : ∀ t, ¬ Paired t.1 t.2 → w t = 0)
    (hw : ∀ t, Paired t.1 t.2 → L ^ (both t.1 t.2).card * ‖w t‖ ≤ C) :
    L ^ j * ‖∑ t, w t‖ ≤ (2 : ℝ) ^ (2*j) * ((j : ℝ) ^ (2*j) * (n : ℝ) ^ j * C) := by
  classical
  let S := univ.filter fun t : Assign j n × Assign j n => Paired t.1 t.2
  let k (t : Assign j n × Assign j n) := (both t.1 t.2).card
  have hL0 : 0 ≤ L := by linarith
  have hs : ∑ t ∈ S, w t = ∑ t, w t := by
    exact sum_subset (subset_univ S) fun t ht h => h0 t fun e => h (mem_filter.mpr ⟨ht,e⟩)
  have hm (t) (ht : t ∈ S) : k t ∈ range (j+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp ht).2.card_le)
  rw [← hs]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hL0 _)).trans ?_
  rw [← sum_fiberwise_of_maps_to hm, mul_sum]
  have one (l) (hl : l ∈ range (j+1)) :
      L ^ j * ∑ t ∈ S.filter (fun t => k t = l), ‖w t‖ ≤
      (j : ℝ) ^ (2*j) * (n : ℝ) ^ j * C := by
    have hj := Nat.le_of_lt_succ (mem_range.mp hl)
    let T := S.filter fun t => k t = l
    have hT : (T.card : ℝ) ≤ (j : ℝ) ^ (2*j) * (n : ℝ) ^ l := by
      have sub : T ⊆ univ.filter (fun t => k t = l) :=
        filter_subset_filter _ (subset_univ S)
      have hc := (card_le_card sub).trans (count_words j n l)
      have hb := hc.trans (Nat.mul_le_mul_right (n^l) (Nat.pow_le_pow_left hj (2*j)))
      exact_mod_cast hb
    have h1 : L ^ l * ∑ t ∈ T, ‖w t‖ ≤ T.card * C := by
      rw [mul_sum]
      refine (sum_le_sum (g := fun _ => C) ?_).trans (by simp)
      intro t ht
      obtain ⟨ht,he⟩ := mem_filter.mp ht
      rw [← he]
      exact hw t (mem_filter.mp ht).2
    calc
      _ = L ^ (j-l) * (L ^ l * ∑ t ∈ T, ‖w t‖) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
      _ ≤ (n : ℝ) ^ (j-l) * (((j : ℝ) ^ (2*j) * (n : ℝ) ^ l) * C) :=
        mul_le_mul (pow_le_pow_left₀ hL0 hn _) (h1.trans (mul_le_mul_of_nonneg_right hT hC))
          (mul_nonneg (pow_nonneg hL0 _) (sum_nonneg fun _ _ => norm_nonneg _)) (by positivity)
      _ = _ := by
        rw [← mul_assoc, mul_left_comm, ← pow_add, Nat.sub_add_cancel hj]
  refine (sum_le_sum one).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hj : j + 1 ≤ 2 ^ (2*j) := by
    have := Nat.lt_two_pow_self (n := j)
    exact (Nat.succ_le_of_lt this).trans (Nat.pow_le_pow_right (by decide) (show j ≤ 2*j by omega))
  exact_mod_cast hj
end SumBound

section Main
variable {D P E : Type*} [MeasurableSpace D] [MeasurableSpace P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] {n j : ℕ}
  {μ : Measure (Sample n D P)} [IsProbabilityMeasure μ]
  {z : P → ℂ} {A : Fin j → D → Op E} {m : Fin j → Op E}
  {f g : Assign j n} {a b : Mask j} {L : ℝ} {B : Fin j → ℝ}

/-- Single active chain. Each subject is peeled once, regardless of how
many other occurrences it has earlier in the chain. -/
theorem spanning_tree (hi : iIndepFun (fun i (x : Sample n D P) => x i) μ)
    (hz : Regular z) (hb : Budget μ z A m L B) (hL : 1 ≤ L)
    (f : Assign j n) {v : E} (hv : ‖v‖ ≤ 1) {p : E →L[ℂ] ℂ} (hp : ‖p‖ ≤ 1)
    {C : ℝ} (hC : 0 ≤ C) (hB : ∏ r, B r ≤ C ^ j * L ^ (2*j-1)) :
    (∫ x, ‖word (chain j v p) (slot z A m (fun _ => true)) f x‖^2 ∂μ) ≤
      C ^ j * L ^ (2*j - (sites f).card - 1) := by
  have ht := (tree hi hz hb hL f (fun _ => true) hv hp).trans hB
  simp only [active, lost, filter_true, ne_eq, not_true_eq_false, filter_false, card_empty,
    mul_zero, add_zero] at ht
  have hh : 0 < L := by linarith
  apply le_of_mul_le_mul_left _ (pow_pos hh (sites f).card)
  refine ht.trans ?_
  rw [mul_left_comm, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by omega)) (pow_nonneg hC _)

theorem finish_bound {K U : ℝ} (hj : 1 ≤ j) (hL : 1 ≤ L) (hn : L ≤ n)
    (hB : ∏ r, B r ≤ K ^ (2*j) * L ^ (2*j-1))
    (hu : L ^ j * U ≤ (2 : ℝ) ^ (2*j) * ((j : ℝ) ^ (2*j) * (n : ℝ) ^ j *
      ((2 : ℝ) ^ (2*j) * ∏ r, B r))) :
    ((n : ℝ)⁻¹ ^ j * (n : ℝ)⁻¹ ^ j) * U ≤
      (4 * K * j) ^ (2*j) * (n : ℝ) ^ (-(j : ℤ)) * L ^ (j-1) := by
  have hL0 : 0 < L := by linarith
  have hn0 : 0 < (n : ℝ) := hL0.trans_le hn
  rw [zpow_neg, zpow_natCast, inv_pow]
  apply le_of_mul_le_mul_left _ (pow_pos hL0 j)
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB (by positivity))
      (by positivity)) (by positivity)) (by positivity)).trans ?_
  rw [show 2*j-1 = j+(j-1) by omega, pow_add, show (4 : ℝ) = 2*2 by norm_num]
  simp only [mul_pow]
  exact le_of_eq (by field_simp)

variable [NormedSpace ℝ (Op E)] [CompleteSpace (Op E)]

/-- Second moment of the coupled empirical chain, with the same sample
and phases in every slot. The explicit constant is 4K. -/
theorem neumann_second_moment (hz : Phases μ z) (hb : Budget μ z A m L B)
    (hm : ∀ r i, (∫ x, A r (x i).1 ∂μ) = m r)
    (hj : 2 ≤ j) (hL : 1 ≤ L) (hn : L ≤ n)
    {v : E} (hv : ‖v‖ ≤ 1) {p : E →L[ℂ] ℂ} (hp : ‖p‖ ≤ 1)
    {K : ℝ} (hB : ∏ r, B r ≤ K ^ (2*j) * L ^ (2*j-1)) :
    (∫ x, ‖neumann (chain j v p) z A m x‖ ^ 2 ∂μ) ≤
      (4 * K * j) ^ (2*j) * (n : ℝ) ^ (-(j : ℤ)) * L ^ (j-1) := by
  let W := fun f : Assign j n => word (chain j v p) (centered z A m) f
  have hw (f) : Regular (W f) := reg_word (reg_center hz.reg hb.reg) _ _
  have he : neumann (chain j v p) z A m (n := n) =
      fun x => (n : ℂ)⁻¹ ^ j * ∑ f, W f x := funext fun x => expand_neumann _ _ _ _ x
  rw [← norm_cross_self, he, cross_const, cross_sum hw hw, norm_mul, norm_mul,
    RCLike.norm_conj, norm_pow, norm_inv, Complex.norm_natCast]
  apply finish_bound (by omega) hL hn hB
  apply count_sum hL hn (mul_nonneg (by positivity) (prod_nonneg fun r _ => hb.pos r))
    (fun t => cross μ (W t.1) (W t.2))
  · exact fun _ h => unpaired_zero hz hb.reg hm _ h
  · exact fun _ h => paired_cross hz hb hL h hv hp

end Main

section Remainder
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem minkowski_finite {I : Type*} [Fintype I] (F : I → Ω → ℂ)
    (hf : ∀ i, Regular (F i)) :
    Real.sqrt (∫ x, ‖∑ i, F i x‖ ^ 2 ∂μ) ≤
      ∑ i, Real.sqrt (∫ x, ‖F i x‖^2 ∂μ) := by
  rw [← norm_cross_self, cross_sum hf hf, Real.sqrt_le_iff]
  refine ⟨sum_nonneg fun _ _ => Real.sqrt_nonneg _, (norm_sum_le _ _).trans ?_⟩
  rw [Fintype.sum_prod_type, sq, sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  exact sum_le_sum fun k _ => cross_cs (hf i) (hf k)

theorem reg_neumann {D P V : Type*} [MeasurableSpace D] [MeasurableSpace P]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {n j : ℕ} {z : P → ℂ} {A : Fin j → D → V}
    (hz : Regular z) (ha : ∀ r, Regular (A r)) (Φ : Form j V) (m : Fin j → V) :
    Regular (neumann (n := n) Φ z A m) := by
  rw [show neumann (n := n) Φ z A m =
      fun x => (n : ℂ)⁻¹ ^ j * ∑ f, word Φ (centered z A m) f x from
        funext fun x => expand_neumann _ _ _ _ x]
  exact (Regular.const _).mul (reg_sum fun f => reg_word (reg_center hz ha) Φ f)

/-- Minkowski for the truncated series. No independence between orders is required. -/
theorem truncated_neumann {m n : ℕ} {C L : ℝ} (hC : 0 ≤ C) (hL : 1 ≤ L)
    (F : ℕ → Ω → ℂ) (hr : ∀ j ∈ Icc 2 m, Regular (F j))
    (hb : ∀ j ∈ Icc 2 m, (∫ x, ‖F j x‖^2 ∂μ) ≤
      (C*j)^(2*j) * (n : ℝ)^(-(j : ℤ)) * L^(j-1)) :
    Real.sqrt (∫ x, ‖∑ j ∈ Icc 2 m, F j x‖ ^ 2 ∂μ) ≤
      ∑ j ∈ Icc 2 m, (C*j)^j * (n : ℝ)^(-(j : ℝ)/2) * L^(((j-1 : ℕ) : ℝ)/2) := by
  let s := Icc 2 m
  have h0 : 0 ≤ L := by linarith
  have he := minkowski_finite (μ := μ) (fun j : ↥s => F j) (fun j => hr _ j.property)
  have hs (g : ℕ → ℝ) : (∑ j : ↥s, g j) = ∑ j ∈ s, g j :=
    (Finset.sum_subtype s (fun _ => Iff.rfl) g).symm
  have ht (x : Ω) : (∑ j : ↥s, F j x) = ∑ j ∈ s, F j x :=
    (Finset.sum_subtype s (fun _ => Iff.rfl) (fun j => F j x)).symm
  simp only [ht] at he
  rw [hs (fun j => Real.sqrt (∫ x, ‖F j x‖^2 ∂μ))] at he
  refine he.trans (sum_le_sum fun j hj => Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
  refine (hb j hj).trans (le_of_eq ?_)
  rw [mul_pow _ _ 2, mul_pow _ _ 2, ← pow_mul, mul_comm j 2,
    ← Real.rpow_mul_natCast (Nat.cast_nonneg n), ← Real.rpow_mul_natCast h0]
  norm_num [div_mul_cancel₀, Real.rpow_neg (Nat.cast_nonneg n)]
end Remainder

section HilbertExtras
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem dist_sq (x y : Complexify H) :
    dist x y ^ 2 = dist x.1 y.1 ^ 2 + dist x.2 y.2 ^ 2 := by
  simp only [dist_eq_norm, norm_sq]
  rfl

instance [CompleteSpace H] : CompleteSpace (Complexify H) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have aux (p : Complexify H → H) (hp : ∀ x y, dist (p x) (p y) ≤ dist x y) :
      CauchySeq (fun i => p (u i)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu ε he
    exact ⟨N,fun i hi k hk => (hp _ _).trans_lt (hN i hi k hk)⟩
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete
    (aux (fun x => x.1) fun x y => (sq_le_sq₀ dist_nonneg dist_nonneg).mp
      (by rw [dist_sq]; exact le_add_of_nonneg_right (sq_nonneg _)))
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete
    (aux (fun x => x.2) fun x y => (sq_le_sq₀ dist_nonneg dist_nonneg).mp
      (by rw [dist_sq]; exact le_add_of_nonneg_left (sq_nonneg _)))
  let w : Complexify H := (a,b)
  refine ⟨w, Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp ha (ε/2) (by positivity),
    Metric.tendsto_nhds.mp hb (ε/2) (by positivity)] with i hi hj
  apply (sq_lt_sq₀ dist_nonneg he.le).mp
  rw [dist_sq (u i) w]
  exact (add_lt_add (pow_lt_pow_left₀ hi dist_nonneg (by decide : 2 ≠ 0))
    (pow_lt_pow_left₀ hj dist_nonneg (by decide : 2 ≠ 0))).trans_le (by nlinarith)

instance : NormedSpace ℝ (Complexify H) := NormedSpace.restrictScalars ℝ ℂ _
instance : IsScalarTower ℝ ℂ (Complexify H) := IsScalarTower.restrictScalars _ _ _

def reflect (x : Complexify H) : Complexify H := (x.1, -x.2)

theorem norm_reflect (x : Complexify H) : ‖reflect x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq, norm_sq]
  simp [reflect]

theorem bilin_reflect (x : Complexify H) : bilin (reflect x) x = (‖x‖ ^ 2 : ℝ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re, norm_sq]
    simp [reflect,bilin, inner_neg_left]
  · rw [Complex.ofReal_im]
    simp [reflect,bilin, inner_neg_left, real_inner_comm x.2]

theorem norm_bilinCLM_le (x : Complexify H) : ‖bilinCLM x‖ ≤ ‖x‖ :=
  (bilinCLM x).opNorm_le_bound (norm_nonneg _) (norm_bilin_le x)

theorem norm_bilin_real_sq (x : H) (y : Complexify H) :
    ‖bilin (ofReal x) y‖ ^ 2 = ⟪x,y.1⟫_ℝ ^ 2 + ⟪x,y.2⟫_ℝ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [bilin,ofReal,Complex.normSq_apply,sq]

def rank (a b : Complexify H) : Op (Complexify H) := (bilinCLM b).smulRight a

theorem rank_apply (a b y : Complexify H) : rank a b y = bilin b y • a := rfl

theorem chain_eq_bilin {k : ℕ} (x w v : Complexify H) (p : Complexify H →L[ℂ] ℂ)
    (h : p v = 1) (T : Fin (k+2) → Op (Complexify H))
    (hx : T 0 = rank v x) (hw : T (Fin.last (k+1)) = p.smulRight w) :
    chain (k+2) v p T = bilin x
      ((List.ofFn (fun r : Fin k => T (r.castSucc.succ))).prod w) := by
  change p ((List.ofFn T).prod v) = _
  rw [List.ofFn_succ, List.ofFn_succ' (fun i : Fin (k+1) => T i.succ)]
  simp [hx, Fin.succ_last, hw, List.concat_eq_append, rank_apply, h]

end HilbertExtras

section RealRank
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem rank_real (a b : H) :
    rank (ofReal a) (ofReal b) = complexifyOp ((innerSL ℝ b).smulRight a) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [rank_apply]
  change bilin (ofReal b) x • ofReal a =
    (⟪b,x.1⟫_ℝ • a, ⟪b,x.2⟫_ℝ • a)
  apply pair_ext
  · rw [smul_fst]
    simp [bilin,ofReal]
  · rw [smul_snd]
    simp [bilin,ofReal]

end RealRank

section Evaluation
variable {D P E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}

def empirical (z : P → ℂ) (X : D → E) (m : E) (x : Sample n D P) : E :=
  (n : ℂ)⁻¹ • (∑ i, z (x i).2 • X (x i).1) - m

theorem empirical_def (hn : n ≠ 0) (z : P → ℂ) (X : D → E) (m : E) (x : Sample n D P) :
    (n : ℂ)⁻¹ • (∑ i, (z (x i).2 • X (x i).1 - m)) = empirical z X m x := by
  rw [sum_sub_distrib, smul_sub, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
    inv_smul_smul₀ (by exact_mod_cast hn)]
  rfl

theorem empirical_map {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (L : E →L[ℂ] G) (z : P → ℂ) (X : D → E) (m : E) (x : Sample n D P) :
    empirical z (fun d => L (X d)) (L m) x = L (empirical z X m x) := by
  simp [empirical, map_sum]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {k : ℕ}

def leftEnd (u : Complexify H) : Complexify H →L[ℂ] Op (Complexify H) :=
  ((ContinuousLinearMap.smulRightL ℂ (Complexify H) (Complexify H)).flip u).comp bilinCLM

def rightEnd (p : Complexify H →L[ℂ] ℂ) : Complexify H →L[ℂ] Op (Complexify H) :=
  ContinuousLinearMap.smulRightL ℂ (Complexify H) (Complexify H) p

/-- Undo the two rank-one endpoint embeddings. The first vector has mean
zero. The remaining vectors and operators are centered after weighting. -/
theorem neumann_eq_bilin (hn : n ≠ 0) (z : P → ℂ)
    (A : Fin (k+2) → D → Op (Complexify H)) (m : Fin (k+2) → Op (Complexify H))
    (v w : D → Complexify H) (w₀ u : Complexify H) (p : Complexify H →L[ℂ] ℂ)
    (hu : p u = 1) (hl : ∀ d, A 0 d = leftEnd u (v d)) (hl₀ : m 0 = 0)
    (hr : ∀ d, A (Fin.last (k+1)) d = rightEnd p (w d))
    (hr₀ : m (Fin.last (k+1)) = rightEnd p w₀) (x : Sample n D P) :
    neumann (chain (k+2) u p) z A m x =
    bilin ((n : ℂ)⁻¹ • ∑ i, z (x i).2 • v (x i).1)
      ((List.ofFn fun r : Fin k => empirical z (A r.castSucc.succ) (m r.castSucc.succ) x).prod
        (empirical z w w₀ x)) := by
  have he (r) : (n : ℂ)⁻¹ • ∑ i, centered z A m r (x i) = empirical z (A r) (m r) x :=
    empirical_def hn z (A r) (m r) x
  simp only [neumann, he]
  apply chain_eq_bilin _ _ _ _ hu
  · simp only [funext hl, hl₀]
    rw [← map_zero (leftEnd u), empirical_map]
    simp only [empirical,sub_zero]
    rfl
  · rw [funext hr,hr₀,empirical_map]
    rfl
end Evaluation

section Covariance
variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {a b : Ω → H} {C : ℝ}

def realLift : H →L[ℝ] Complexify H :=
  LinearMap.mkContinuous
    { toFun := ofReal
      map_add' := fun x y => by
        apply pair_ext
        · rfl
        · change (0 : H) = 0 + 0
          rw [zero_add]
      map_smul' := fun t x => by
        change ofReal (t • x) = (t : ℂ) • ofReal x
        apply pair_ext
        · rw [smul_fst]
          simp [ofReal]
        · rw [smul_snd]
          simp [ofReal] }
    1 (by intro x; change ‖ofReal x‖ ≤ _; simp)

theorem reg_lift (ha : Regular a) : Regular (fun x => ofReal (a x)) := by
  obtain ⟨M,hM,h⟩ := ha.bd
  exact ⟨realLift.continuous.comp_stronglyMeasurable ha.sm,M,hM,fun x => by simpa using h x⟩

theorem Regular.post {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {f : Ω → U} (hf : Regular f)
    (T : U →L[ℂ] W) : Regular (fun x => T (f x)) := by
  obtain ⟨M,hM,h⟩ := hf.bd
  exact ⟨T.continuous.comp_stronglyMeasurable hf.sm, ‖T‖*M,by positivity,
    fun x => (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h x) (norm_nonneg _))⟩

theorem reg_proj (ha : Regular a) (y : Complexify H) :
    Regular (fun x => bilin (ofReal (a x)) y) :=
  ((reg_lift ha).post bilinCLM).ev (Regular.const y)

def Covariance (μ : Measure Ω) (a : Ω → H) (C : ℝ) :=
  ∀ y : H, (∫ x, ⟪a x,y⟫_ℝ ^ 2 ∂μ) ≤ C * ‖y‖ ^ 2

theorem covariance_complex (ha : Regular a) (hc : Covariance μ a C) (y : Complexify H) :
    (∫ x, ‖bilin (ofReal (a x)) y‖^2 ∂μ) ≤ C * ‖y‖^2 := by
  have hi (w : H) : Integrable (fun x => ⟪a x,w⟫_ℝ ^ 2) μ := by
    obtain ⟨M,hM,h⟩ := ha.bd
    have hr : Regular (fun x => ⟪a x,w⟫_ℝ) :=
      ⟨ha.sm.inner stronglyMeasurable_const,M * ‖w‖,by positivity,
        fun x => (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h x) (norm_nonneg _))⟩
    simpa using hr.sqNorm.int (μ := μ)
  simp only [norm_bilin_real_sq,integral_add (hi _) (hi _)]
  rw [norm_sq, mul_add]
  exact add_le_add (hc _) (hc _)

theorem projected_pair (ha : Regular a) (hb : Regular b) (hC : 0 ≤ C)
    (ca : Covariance μ a C) (cb : Covariance μ b C) (w y : Complexify H) :
    (∫ x, ‖bilin (ofReal (a x)) w‖ * ‖bilin (ofReal (b x)) y‖ ∂μ) ≤
      C * ‖w‖ * ‖y‖ := by
  have hr {f : Ω → ℂ} (hf : Regular f) : Regular (fun x => ((‖f x‖ : ℝ) : ℂ)) := by
    obtain ⟨M,hM,h⟩ := hf.bd
    exact ⟨Complex.continuous_ofReal.comp_stronglyMeasurable hf.sm.norm,
      M,hM, fun x => by simpa using h x⟩
  have he := cross_cs (μ := μ) (hr (reg_proj ha w)) (hr (reg_proj hb y))
  simp [cross, ← Complex.ofReal_mul, integral_complex_ofReal] at he
  refine (le_abs_self _).trans (he.trans ?_)
  refine (mul_le_mul (Real.sqrt_le_sqrt (covariance_complex ha ca w))
    (Real.sqrt_le_sqrt (covariance_complex hb cb y)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ?_
  rw [Real.sqrt_mul hC, Real.sqrt_mul hC, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _), mul_mul_mul_comm, Real.mul_self_sqrt hC, mul_assoc]

end Covariance

section RankSum
variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {R : ℕ}
  {a b : Fin R → Ω → H} {c : Fin R → Ω → ℂ} {U L d : ℝ}

/-- Coefficients may depend on the subject. Zero padding permits fewer than R terms. -/
def rankSum (a b : Fin R → Ω → H) (c : Fin R → Ω → ℂ) (x : Ω) : Op (Complexify H) :=
  ∑ t, c t x • rank (ofReal (a t x)) (ofReal (b t x))

omit [MeasurableSpace Ω] in
theorem rankSum_apply (x : Ω) (y : Complexify H) :
    rankSum a b c x y =
      ∑ t, c t x • (bilin (ofReal (b t x)) y • ofReal (a t x)) := by
  simp [rankSum,rank_apply]

omit [MeasurableSpace Ω] in
theorem rankSum_sq (ha : ∀ t x, ‖a t x‖ ^ 2 ≤ d)
    (hc : ∀ t x, ‖c t x‖ ≤ U) (x : Ω) (y : Complexify H) :
    ‖rankSum a b c x y‖^2 ≤ R * ∑ t, U ^ 2 * (‖bilin (ofReal (b t x)) y‖ ^ 2 * d) := by
  rw [rankSum_apply]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (sq_sum_le_card_mul_sum_sq.trans ?_)
  rw [card_univ, Fintype.card_fin]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro t _
  rw [norm_smul, norm_smul, norm_ofReal, mul_pow, mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hc _ _) _)
    (mul_le_mul_of_nonneg_left (ha _ _) (sq_nonneg _)) (by positivity) (sq_nonneg _)

omit [MeasurableSpace Ω] in
theorem rankSum_worst (hd : 0 ≤ d) (ha : ∀ t x, ‖a t x‖ ^ 2 ≤ d)
    (hb : ∀ t x, ‖b t x‖ ^ 2 ≤ L) (hc : ∀ t x, ‖c t x‖ ≤ U)
    (x : Ω) (y : Complexify H) :
    ‖rankSum a b c x y‖^2 ≤ (R*U)^2 * d * L * ‖y‖^2 := by
  refine (rankSum_sq (b := b) ha hc x y).trans ?_
  have h (t : Fin R) : ‖bilin (ofReal (b t x)) y‖ ^ 2 ≤ L * ‖y‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_bilin_le _ _) _).trans ?_
    rw [mul_pow,norm_ofReal]
    exact mul_le_mul_of_nonneg_right (hb _ _) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun t _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h t) hd) (sq_nonneg U))
    (Nat.cast_nonneg R)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem rankSum_fresh (hd : 0 ≤ d) (ha : ∀ t x, ‖a t x‖ ^ 2 ≤ d)
    (hb : ∀ t, Regular (b t)) (cb : ∀ t, Covariance μ (b t) U)
    (hc : ∀ t x, ‖c t x‖ ≤ U) (y : Complexify H) :
    (∫ x, ‖rankSum a b c x y‖^2 ∂μ) ≤ (R*U)^2 * d * U * ‖y‖^2 := by
  let T (t : Fin R) (x : Ω) := U ^ 2 * (‖bilin (ofReal (b t x)) y‖ ^ 2 * d)
  have hT (t) : Integrable (T t) μ := (((reg_proj (hb t) y).sqNorm.int).mul_const d).const_mul _
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((integrable_finsetSum _ fun t _ => hT t).const_mul (R : ℝ))
    (.of_forall fun x => rankSum_sq ha hc x y)).trans ?_
  rw [integral_const_mul, integral_finsetSum _ (fun t _ => hT t)]
  have he (t) : (∫ x, T t x ∂μ) ≤ U^2 * ((U * ‖y‖^2)*d) := by
    unfold T
    rw [integral_const_mul, integral_mul_const]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (covariance_complex (hb t) (cb t) y) hd) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun t _ => he t))
    (Nat.cast_nonneg R)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)
end RankSum

section Population
variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {R : ℕ}
  {a b : Fin R → Ω → H} {c : Fin R → Ω → ℂ} {U L d : ℝ}

omit [MeasurableSpace Ω] in
theorem rankSum_test (hc : ∀ t x, ‖c t x‖ ≤ U)
    (x : Ω) (w y : Complexify H) :
    ‖bilin w (rankSum a b c x y)‖ ≤
      ∑ t, U * (‖bilin (ofReal (a t x)) w‖ * ‖bilin (ofReal (b t x)) y‖) := by
  change ‖bilinCLM w _‖ ≤ _
  rw [rankSum_apply, map_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro t _
  rw [map_smul, map_smul, norm_smul,norm_smul]
  change ‖c t x‖ * (‖bilin _ y‖ * ‖bilin w _‖) ≤ _
  rw [bilin_symm w, mul_comm ‖bilin _ y‖]
  exact mul_le_mul_of_nonneg_right (hc _ _) (by positivity)

theorem rankSum_population [CompleteSpace H]
    (hU : 0 ≤ U) (ha : ∀ t, Regular (a t)) (hb : ∀ t, Regular (b t))
    (ca : ∀ t, Covariance μ (a t) U) (cb : ∀ t, Covariance μ (b t) U)
    (hc : ∀ t x, ‖c t x‖ ≤ U) (hr : Regular (rankSum a b c)) (y : Complexify H) :
    ‖∫ x, rankSum a b c x y ∂μ‖ ≤ R * U^2 * ‖y‖ := by
  let v := ∫ x, rankSum a b c x y ∂μ
  let w := reflect v
  have hv : ‖bilin w v‖ = ‖v‖^2 := by
    rw [bilin_reflect, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  let T (t : Fin R) (x : Ω) :=
    U * (‖bilin (ofReal (a t x)) w‖ * ‖bilin (ofReal (b t x)) y‖)
  have hT (t) : Integrable (T t) μ := by
    have h := ((reg_proj (ha t) w).mul (reg_proj (hb t) y)).int (μ := μ)
    simpa only [T, norm_mul] using h.norm.const_mul U
  have hs : ‖v‖^2 ≤ R * (U * (U * ‖w‖ * ‖y‖)) := by
    rw [← hv]
    change ‖bilinCLM w (∫ x, rankSum a b c x y ∂μ)‖ ≤ _
    rw [← (bilinCLM w).integral_comp_comm (hr.ev (Regular.const y)).int]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
      (integrable_finsetSum _ fun t _ => hT t)
      (.of_forall fun x => rankSum_test hc x w y)).trans ?_
    rw [integral_finsetSum _ (fun t _ => hT t)]
    have ht (t) : (∫ x, T t x ∂μ) ≤ U * (U * ‖w‖ * ‖y‖) := by
      unfold T
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (projected_pair (ha t) (hb t) hU (ca t) (cb t) w y) hU
    simpa using sum_le_sum (s := univ) (fun t _ => ht t)
  rw [show ‖w‖ = ‖v‖ from norm_reflect v] at hs
  change ‖v‖ ≤ _
  rcases (norm_nonneg v).eq_or_lt with e | e
  · rw [← e]; positivity
  apply le_of_mul_le_mul_left _ e
  rw [← sq]
  exact hs.trans (le_of_eq (by ring))

end Population

section RankEstimates
variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {R : ℕ}
  {a b : Fin R → Ω → H} {c : Fin R → Ω → ℂ} {U L d : ℝ}

omit [MeasurableSpace Ω] in
theorem post_sq (hU : 0 ≤ U) {Q : Op (Complexify H)} (hq : ‖Q‖ ≤ U)
    {s : ℂ} (hs : ‖s‖ ≤ U) (v : Complexify H) :
    ‖s • Q v‖ ^ 2 ≤ U ^ 4 * ‖v‖ ^ 2 := by
  rw [norm_smul]
  have h := mul_le_mul (show ‖s‖ ≤ U from hs)
    ((Q.le_opNorm v).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _))) (norm_nonneg _) hU
  refine (pow_le_pow_left₀ (by positivity) h 2).trans ?_
  exact le_of_eq (by ring)

omit [MeasurableSpace Ω] in
theorem weighted_worst (hd : 0 ≤ d) (hL : 1 ≤ L) (hU : 1 ≤ U)
    (ha : ∀ t x, ‖a t x‖ ^ 2 ≤ d) (hb : ∀ t x, ‖b t x‖ ^ 2 ≤ L)
    (hc : ∀ t x, ‖c t x‖ ≤ U) {Q : Op (Complexify H)} (hq : ‖Q‖ ≤ U)
    {s : ℂ} (hs : ‖s‖ ≤ U) (x : Ω) (y : Complexify H) :
    ‖s • Q (rankSum a b c x y)‖^2 ≤ ((R * U^4)^2 * d * L) * ‖y‖^2 := by
  have hL0 : 0 ≤ L := by linarith
  refine (post_sq (by linarith) hq hs _).trans
    ((mul_le_mul_of_nonneg_left (rankSum_worst hd ha hb hc x y) (by positivity)).trans ?_)
  calc
    _ = (R : ℝ)^2 * U^6 * d * L * ‖y‖^2 := by ring
    _ ≤ (R : ℝ)^2 * U^8 * d * L * ‖y‖^2 := by
      gcongr
      norm_num
    _ = _ := by ring

theorem weighted_fresh (hd : 0 ≤ d) (hL : 1 ≤ L) (hU : 1 ≤ U)
    (ha : ∀ t x, ‖a t x‖ ^ 2 ≤ d)
    (hb : ∀ t, Regular (b t)) (cb : ∀ t, Covariance μ (b t) U)
    (hc : ∀ t x, ‖c t x‖ ≤ U) (hr : Regular (rankSum a b c))
    {Q : Op (Complexify H)} (hq : ‖Q‖ ≤ U)
    {s : Ω → ℂ} (hs : ∀ x, ‖s x‖ ≤ U) (y : Complexify H) :
    L * (∫ x, ‖s x • Q (rankSum a b c x y)‖ ^ 2 ∂μ) ≤ ((R * U^4)^2 * d * L) * ‖y‖ ^ 2 := by
  have hL0 : 0 ≤ L := by linarith
  have hU0 : 0 ≤ U := by linarith
  have h1 : (∫ x, ‖s x • Q (rankSum a b c x y)‖ ^ 2 ∂μ) ≤
      U^4 * (∫ x, ‖rankSum a b c x y‖^2 ∂μ) := by
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
      ((hr.ev (Regular.const y)).sqNorm.int.const_mul _)
      (.of_forall fun x => post_sq hU0 hq (hs x) _)
  refine (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left
    (rankSum_fresh hd ha hb cb hc y) (by positivity))) hL0).trans ?_
  calc
    _ = (R : ℝ)^2 * U^7 * d * L * ‖y‖^2 := by ring
    _ ≤ (R : ℝ)^2 * U^8 * d * L * ‖y‖^2 := by
      gcongr
      norm_num
    _ = _ := by ring

theorem post_mean [CompleteSpace H] (hU : 1 ≤ U)
    (ha : ∀ t, Regular (a t)) (hb : ∀ t, Regular (b t))
    (ca : ∀ t, Covariance μ (a t) U) (cb : ∀ t, Covariance μ (b t) U)
    (hc : ∀ t x, ‖c t x‖ ≤ U) (hr : Regular (rankSum a b c))
    {Q : Op (Complexify H)} (hq : ‖Q‖ ≤ U) (y : Complexify H) :
    L ^ 2 * ‖(∫ x, Q.comp (rankSum a b c x) ∂μ) y‖^2 ≤ ((R * U^4)^2 * L * L) * ‖y‖^2 := by
  have hU0 : 0 ≤ U := by linarith
  have hq' : Regular (fun x => Q.comp (rankSum a b c x)) :=
    hr.post (ContinuousLinearMap.compL ℂ _ _ _ Q)
  rw [ContinuousLinearMap.integral_apply hq'.int]
  simp only [ContinuousLinearMap.comp_apply]
  rw [Q.integral_comp_comm (hr.ev (Regular.const y)).int]
  have ht := (Q.le_opNorm _).trans (mul_le_mul hq
    (rankSum_population hU0 ha hb ca cb hc hr y) (norm_nonneg _) hU0)
  have h : U * (R * U^2 * ‖y‖) ≤ R * U^4 * ‖y‖ := by
    rw [show U * (R * U^2 * ‖y‖) = R * U^3 * ‖y‖ by ring]
    gcongr
    norm_num
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (ht.trans h) 2) (sq_nonneg L)).trans ?_
  exact le_of_eq (by ring)
end RankEstimates

section Regularity
variable {D E : Type*} [MeasurableSpace D] [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem reg_outer {u : D → E →L[ℂ] ℂ} {v : D → E} (hu : Regular u) (hv : Regular v) :
    Regular (fun x => (u x).smulRight (v x)) := by
  obtain ⟨M,hM,h⟩ := hu.bd
  obtain ⟨N,hN,k⟩ := hv.bd
  have ht : Continuous (fun q : (E →L[ℂ] ℂ) × E => q.1.smulRight q.2) :=
    ((ContinuousLinearMap.smulRightL ℂ E E).continuous.comp continuous_fst).clm_apply continuous_snd
  refine ⟨ht.comp_stronglyMeasurable (hu.sm.prodMk hv.sm), M * N, by positivity, fun x => ?_⟩
  rw [ContinuousLinearMap.norm_smulRight_apply]
  exact mul_le_mul (h x) (k x) (norm_nonneg _) hM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : ℕ}
    {a b : Fin R → D → H} {c : Fin R → D → ℂ}

theorem reg_rankSum (ha : ∀ t, Regular (a t)) (hb : ∀ t, Regular (b t))
    (hc : ∀ t, Regular (c t)) : Regular (rankSum a b c) := by
  apply reg_sum (w := fun t x => c t x • rank (ofReal (a t x)) (ofReal (b t x)))
  intro t
  exact (hc t).smul (reg_outer ((reg_lift (hb t)).post (W := Complexify H →L[ℂ] ℂ)
    (bilinCLM (H := H))) (reg_lift (ha t)))

end Regularity

section Model
variable {D P H : Type*} [MeasurableSpace D] [MeasurableSpace P]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n j R : ℕ}
  {μ : Measure (Sample n D P)} [IsProbabilityMeasure μ]
  {z : P → ℂ} {m : Fin j → Op (Complexify H)}
  {L U : ℝ} {e : Fin j}

/-- At the left endpoint use a fixed unit output direction. -/
def leverage (L : ℝ) (e r : Fin j) : ℝ := if r = e then 1 else L

/-- Real subject features and possibly complex deterministic postcomposition.
The single bound U can be taken as the maximum of 1, M, the coefficient
bound, the deterministic operator bound, and the covariance constant. -/
structure Factors (μ : Measure (Sample n D P)) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (e : Fin j) (R : ℕ) (L U : ℝ) where
  a : Fin j → Fin R → D → H
  b : Fin j → Fin R → D → H
  c : Fin j → Fin R → D → ℂ
  Q : Fin j → Op (Complexify H)
  ra : ∀ r t, Regular (a r t)
  rb : ∀ r t, Regular (b r t)
  rc : ∀ r t, Regular (c r t)
  qa : ∀ r t x, ‖a r t x‖ ^ 2 ≤ leverage L e r
  qb : ∀ r t x, ‖b r t x‖ ^ 2 ≤ L
  cc : ∀ r t x, ‖c r t x‖ ≤ U
  cq : ∀ r, ‖Q r‖ ≤ U
  ca : ∀ r t i, Covariance μ (fun x => a r t (x i).1) U
  cb : ∀ r t i, Covariance μ (fun x => b r t (x i).1) U

def Factors.op (F : Factors μ H e R L U) (r : Fin j) (d : D) :=
  (F.Q r).comp (rankSum (F.a r) (F.b r) (F.c r) d)

def costs (e : Fin j) (K L : ℝ) (r : Fin j) := K^2 * leverage L e r * L

theorem prod_costs (e : Fin j) (K L : ℝ) :
    (∏ r, costs e K L r) = K^(2*j) * L^(2*j-1) := by
  have he : (∏ r, leverage L e r) = L^(j-1) := by
    rw [← prod_erase_mul _ _ (mem_univ e)]
    have hh : ∏ r ∈ univ.erase e, leverage L e r = ∏ _r ∈ univ.erase e, L :=
      prod_congr rfl fun r hr => ite_eq_right (ne_of_mem_erase hr)
    rw [hh,prod_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    simp [leverage]
  simp only [costs, prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,he]
  rw [← pow_mul,mul_assoc,← pow_add]
  congr 2
  have := e.isLt
  omega

variable [CompleteSpace H]

set_option maxHeartbeats 800000 in
theorem Factors.budget (F : Factors μ H e R L U) (hL : 1 ≤ L) (hU : 1 ≤ U)
    (hz : ∀ p, ‖z p‖ ≤ U) (i₀ : Fin n)
    (hm : ∀ r i, (∫ x, F.op r (x i).1 ∂μ) = m r) (he : m e = 0) :
    Budget μ z F.op m L (costs e (R * U^4) L) := by
  have hL0 : 0 ≤ L := by linarith
  have hd (r) : 0 ≤ leverage L e r := by unfold leverage; split <;> linarith
  have hr (r) := reg_rankSum (F.ra r) (F.rb r) (F.rc r)
  have hv (i : Fin n) : Measurable (fun x : Sample n D P => (x i).1) :=
    (measurable_pi_apply i).fst
  constructor
  · exact fun r => mul_nonneg (mul_nonneg (sq_nonneg _) (hd r)) hL0
  · exact fun r => (hr r).post (ContinuousLinearMap.compL ℂ _ _ _ (F.Q r))
  · intro r d p y
    exact weighted_worst (hd r) hL hU (F.qa r) (F.qb r) (F.cc r) (F.cq r) (hz p) d y
  · intro r i y
    exact weighted_fresh (μ := μ) (a := fun t (x : Sample n D P) => F.a r t (x i).1) (c := fun t (x : Sample n D P) => F.c r t (x i).1)
      (s := fun x : Sample n D P => z (x i).2) (hd r) hL hU (fun t x => F.qa r t (x i).1)
      (fun t => (F.rb r t).comp (hv i)) (fun t => F.cb r t i)
      (fun t x => F.cc r t (x i).1) ((hr r).comp (hv i)) (F.cq r) (fun x => hz (x i).2) y
  · intro r y
    by_cases h : r = e
    · rw [h,he]
      change L ^ 2 * ‖(0 : Complexify H)‖ ^ 2 ≤ _
      rw [norm_zero, sq (0 : ℝ), zero_mul, mul_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hd e)) hL0) (sq_nonneg _)
    rw [← hm r i₀]
    simp only [costs,leverage,ite_eq_right h]
    exact post_mean (μ := μ) (c := fun t (x : Sample n D P) => F.c r t (x i₀).1) hU
      (fun t => (F.ra r t).comp (hv i₀)) (fun t => (F.rb r t).comp (hv i₀))
      (fun t => F.ca r t i₀) (fun t => F.cb r t i₀) (fun t x => F.cc r t (x i₀).1)
      ((hr r).comp (hv i₀)) (F.cq r) y

/-- The rank-sum version, with all operator budgets derived from the real
leverage and covariance inequalities. -/
theorem rank_neumann_second_moment (F : Factors μ H e R L U)
    (hL : 1 ≤ L) (hn : L ≤ n) (hU : 1 ≤ U) (hj : 2 ≤ j)
    (hz : Phases μ z) (hM : ∀ p, ‖z p‖ ≤ U)
    (hm : ∀ r i, (∫ x, F.op r (x i).1 ∂μ) = m r) (he : m e = 0)
    {v : Complexify H} (hv : ‖v‖ ≤ 1) {p : Complexify H →L[ℂ] ℂ} (hp : ‖p‖ ≤ 1) :
    (∫ x, ‖neumann (chain j v p) z F.op m x‖ ^ 2 ∂μ) ≤
      (4 * (R * U^4) * j) ^ (2*j) * (n : ℝ) ^ (-(j : ℤ)) * L ^ (j-1) := by
  have hn0 : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
  exact neumann_second_moment hz (F.budget hL hU hM ⟨0,hn0⟩ hm he) hm hj hL hn hv hp
    (prod_costs e _ L).le
end Model

section Unweighted
variable {D P H : Type*} [MeasurableSpace D] [MeasurableSpace P]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n j R : ℕ}
  {μ : Measure (Sample n D P)} [IsProbabilityMeasure μ]
  {z : P → ℂ} {m : Fin j → Op (Complexify H)}
  {L U : ℝ} {e : Fin j}

/-- Single unweighted chain of rank sums. This specialization does not
require phases or phase moment hypotheses. -/
theorem rank_spanning_tree [CompleteSpace H] (F : Factors μ H e R L U)
    (hL : 1 ≤ L) (hU : 1 ≤ U)
    (hi : iIndepFun (fun i (x : Sample n D P) => x i) μ)
    (hm : ∀ r i, (∫ x, F.op r (x i).1 ∂μ) = m r) (he : m e = 0)
    {v : Complexify H} (hv : ‖v‖ ≤ 1) {p : Complexify H →L[ℂ] ℂ} (hp : ‖p‖ ≤ 1)
    (f : Assign j n) :
    (∫ x, ‖chain j v p (fun r => F.op r (x (f r)).1)‖ ^ 2 ∂μ) ≤
      ((R * U^4)^2)^j * L ^ (2*j - (sites f).card - 1) := by
  have hb := F.budget (z := fun _ => 1) hL hU (by simpa using fun _ : P => hU) (f e) hm he
  have hh := spanning_tree hi (Regular.const 1) hb hL f hv hp (sq_nonneg (R * U^4))
    (by rw [prod_costs, pow_mul])
  simpa [word,slot] using hh

end Unweighted

/-- Almost-sure version of the phase hypotheses. The seed may itself be the phase. -/
structure AEPhases {n : ℕ} {D P : Type*} [MeasurableSpace D] [MeasurableSpace P]
    (μ : Measure (Sample n D P)) (z : P → ℂ) (M : ℝ) : Prop where
  ind : iIndepFun (fun i (x : Sample n D P) => x i) μ
  sep : ∀ i, IndepFun (fun x => (x i).2) (fun x => (x i).1) μ
  meas : Measurable z
  bound : ∀ i, ∀ᵐ x ∂μ, ‖z (x i).2‖ ≤ M
  one : ∀ i, (∫ x, z (x i).2 ∂μ) = 1
  vanish : ∀ i k, 2 ≤ k → (∫ x, z (x i).2 ^ (k : ℕ) ∂μ) = 0

section AlmostSure
variable {D P V : Type*} [MeasurableSpace D] [MeasurableSpace P]
  [NormedAddCommGroup V] [NormedSpace ℂ V] {n j : ℕ}
  {μ : Measure (Sample n D P)} [IsProbabilityMeasure μ]
  {z : P → ℂ} {A : Fin j → D → V} {m : Fin j → V}
  {Φ : Form j V} {f g : Assign j n} {a b : Mask j}

omit [IsProbabilityMeasure μ] in
theorem AEPhases.version {U : ℝ} (hz : AEPhases μ z U) (hu : 0 ≤ U) :
    ∃ w, Phases μ w ∧ (∀ p, ‖w p‖ ≤ U) ∧ ∀ᵐ x ∂μ, ∀ i, z (x i).2 = w (x i).2 := by
  let w := fun p => if ‖z p‖ ≤ U then z p else 0
  have hw : Measurable w := hz.meas.ite (measurableSet_le hz.meas.norm measurable_const)
    measurable_const
  have hb (p) : ‖w p‖ ≤ U := by
    unfold w
    split
    · assumption
    · simpa using hu
  have he : ∀ᵐ x ∂μ, ∀ i, z (x i).2 = w (x i).2 := ae_all_iff.mpr fun i => by
    filter_upwards [hz.bound i] with x h
    exact (ite_eq_left h).symm
  refine ⟨w, ⟨hz.ind,hz.sep,⟨hw.stronglyMeasurable,U,hu,hb⟩,?_,?_⟩,hb,he⟩
  · intro i
    rw [← hz.one i]
    exact integral_congr_ae (he.mono fun _ h => (h i).symm)
  · intro i k hk
    rw [← hz.vanish i k hk]
    exact integral_congr_ae (he.mono fun _ h => congrArg (· ^ k) (h i).symm)

omit [MeasurableSpace D] [MeasurableSpace P] in
theorem neumann_congr {w : P → ℂ} (Φ : Form j V) (A : Fin j → D → V)
    (m : Fin j → V) (x : Sample n D P) (he : ∀ i, z (x i).2 = w (x i).2) :
    neumann Φ z A m x = neumann Φ w A m x := by simp only [neumann, centered, he]

theorem cancellation_ae [NormedSpace ℝ V] [CompleteSpace V] {U : ℝ} (hz : AEPhases μ z U)
    (hU : 0 ≤ U) (hA : ∀ r, Regular (A r))
    (hm : ∀ r i, (∫ x, A r (x i).1 ∂μ) = m r) (Φ : Form j V)
    {r : Fin j} (hr : m r = 0) :
    (∫ x, neumann Φ z A m x ∂μ) = 0 := by
  obtain ⟨w,hw,_,he⟩ := hz.version hU
  exact (integral_congr_ae (he.mono fun x h => neumann_congr Φ A m x h)).trans
    (all_orders_cancellation hw hA hm Φ hr)

end AlmostSure

section RankAE
variable {D P H : Type*} [MeasurableSpace D] [MeasurableSpace P]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n j R : ℕ}
  {μ : Measure (Sample n D P)} [IsProbabilityMeasure μ]
  {z : P → ℂ} {m : Fin j → Op (Complexify H)}
  {L U : ℝ} {e : Fin j}

theorem rank_neumann_ae [CompleteSpace H] (F : Factors μ H e R L U)
    (hL : 1 ≤ L) (hn : L ≤ n) (hU : 1 ≤ U) (hj : 2 ≤ j) (hz : AEPhases μ z U)
    (hm : ∀ r i, (∫ x, F.op r (x i).1 ∂μ) = m r) (he : m e = 0)
    {v : Complexify H} (hv : ‖v‖ ≤ 1) {p : Complexify H →L[ℂ] ℂ} (hp : ‖p‖ ≤ 1) :
    (∫ x, ‖neumann (chain j v p) z F.op m x‖ ^ 2 ∂μ) ≤
      (4 * (R * U^4) * j) ^ (2*j) * (n : ℝ) ^ (-(j : ℤ)) * L ^ (j-1) := by
  obtain ⟨w,hw,hM,hwz⟩ := hz.version (by linarith)
  refine le_trans (le_of_eq ?_) (rank_neumann_second_moment F hL hn hU hj hw hM hm he hv hp)
  apply integral_congr_ae
  filter_upwards [hwz] with x h
  rw [neumann_congr _ _ _ _ h]
end RankAE

section RankSeries
variable {D P H : Type*} [MeasurableSpace D] [MeasurableSpace P]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n j R : ℕ}
  {μ : Measure (Sample n D P)} [IsProbabilityMeasure μ]
  {z : P → ℂ} {m : Fin j → Op (Complexify H)}
  {L U : ℝ} {e : Fin j}

/-- Data for one order of the series, including its population centering.
The same joint sample law is used at all orders. -/
structure OrderData (μ : Measure (Sample n D P)) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (j R : ℕ) (L U : ℝ) where
  endpoint : Fin j
  factors : Factors μ H endpoint R L U
  mean : Fin j → Op (Complexify H)
  mean_eq : ∀ r i, (∫ x, factors.op r (x i).1 ∂μ) = mean r
  centered : mean endpoint = 0
  input : Complexify H
  output : Complexify H →L[ℂ] ℂ
  input_bound : ‖input‖ ≤ 1
  output_bound : ‖output‖ ≤ 1

def OrderData.term (T : OrderData μ H j R L U) (z : P → ℂ) : Sample n D P → ℂ :=
  neumann (chain j T.input T.output) z T.factors.op T.mean

theorem rank_truncated [CompleteSpace H] (hL : 1 ≤ L) (hn : L ≤ n) (hU : 1 ≤ U)
    (hz : AEPhases μ z U) (l : ℕ) (T : ∀ i : ↥(Icc 2 l), OrderData μ H i R L U) :
    Real.sqrt (∫ x, ‖∑ i : ↥(Icc 2 l), (T i).term z x‖ ^ 2 ∂μ) ≤
      ∑ j ∈ Icc 2 l, (4 * (R * U^4) * j)^j *
        (n : ℝ)^(-(j : ℝ)/2) * L^(((j-1 : ℕ) : ℝ)/2) := by
  obtain ⟨w,hw,hM,he⟩ := hz.version (by linarith)
  let G (j : ℕ) : Sample n D P → ℂ :=
    if hj : j ∈ Icc 2 l then (T ⟨j,hj⟩).term w else 0
  have heq : (∫ x, ‖∑ i : ↥(Icc 2 l), (T i).term z x‖ ^ 2 ∂μ) =
      ∫ x, ‖∑ j ∈ Icc 2 l, G j x‖ ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [sum_subtype (Icc 2 l) (fun _ => Iff.rfl) (fun i => G i x)]
    congr 2
    apply sum_congr rfl
    intro i _
    simp only [G, dite_eq_left i.property, OrderData.term]
    exact neumann_congr _ _ _ _ hx
  rw [heq]
  have hn0 : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
  apply truncated_neumann (by positivity) hL G
  · intro j hj
    let A := T ⟨j,hj⟩
    rw [show G j = A.term w from dite_eq_left hj]
    exact reg_neumann hw.reg (A.factors.budget hL hU hM ⟨0,hn0⟩ A.mean_eq A.centered).reg _ _
  · intro j hj
    let A := T ⟨j,hj⟩
    rw [show G j = A.term w from dite_eq_left hj]
    exact rank_neumann_second_moment A.factors hL hn hU (mem_Icc.mp hj).1 hw hM
      A.mean_eq A.centered A.input_bound A.output_bound
end RankSeries

#print axioms norm_sq
#print axioms bilin_symm
#print axioms bilin_add_left
#print axioms bilin_add_right
#print axioms bilin_smul_left
#print axioms bilin_smul_right
#print axioms norm_bilin_le
#print axioms norm_complexifyOp
#print axioms bilin_transpose
#print axioms rank_real
#print axioms zero_self_coupling
#print axioms all_orders_cancellation
#print axioms cancellation_ae
#print axioms singleton_zero
#print axioms repeated_zero
#print axioms count_words
#print axioms tree
#print axioms spanning_tree
#print axioms rank_spanning_tree
#print axioms paired_cross
#print axioms neumann_second_moment
#print axioms chain_eq_bilin
#print axioms neumann_eq_bilin
#print axioms covariance_complex
#print axioms rankSum_population
#print axioms Factors.budget
#print axioms rank_neumann_second_moment
#print axioms rank_neumann_ae
#print axioms minkowski_finite
#print axioms truncated_neumann
#print axioms rank_truncated

end ComplexBilinearNeumann
end
