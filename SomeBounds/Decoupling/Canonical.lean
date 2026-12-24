module

public import SomeBounds.Decoupling.FixedPartition
public import SomeBounds.Decoupling.ConvexDecoupling

/-!
# Exact variances of full and split canonical statistics

For a fixed partition, a tuple aligned to selected blocks is the only
ordering of its support in the split. In the full average every ordering
contributes. Theorem `iid_labelled` separates these two counting rules.
Theorem `iid_exact` specializes to a common symmetric kernel of positive order.

The probabilistic step uses `SomeBounds.Decoupling.SlotZero`. Integrating
a fresh copy of a label that is missing from the other tuple kills the
corresponding cross term. This also gives the mean by taking the second
factor to be one.
-/

open MeasureTheory ProbabilityTheory
open scoped Classical
@[expose] public noncomputable section

namespace SomeBounds.Decoupling.FixedPartition.Canonical

variable {Ω I B : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m : ℕ} {b : B → ℕ}

theorem variance_mean {A : Type*} [Fintype A] {X : A → Ω → ℝ}
    (hl : ∀ i, MemLp (X i) 2 μ) (hz : ∀ i, (∫ ω, X i ω ∂μ) = 0) :
    variance (fun ω => avg (fun i => X i ω)) μ =
      (∑ i, ∑ k, ∫ ω, X i ω * X k ω ∂μ) / (Fintype.card A : ℝ)^2 := by
  have hmean : (∫ ω, avg (fun i => X i ω) ∂μ) = 0 := by
    rw [integral_avg (X := X) (fun i => (hl i).integrable (by norm_num))]
    simp [avg, hz]
  have hi (i k : A) : Integrable (fun ω => X i ω * X k ω) μ :=
    (hl i).integrable_mul (hl k)
  have hr (i : A) : Integrable (fun ω => ∑ k, X i ω * X k ω) μ :=
    integrable_finsetSum _ (fun k _ => hi i k)
  rw [variance_eq_integral (X := fun ω => avg (fun i => X i ω)) (lp_mean hl _).aemeasurable]
  simp only [hmean, sub_zero]
  simp only [avg, div_pow]
  simp only [sq, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [integral_div, integral_finsetSum Finset.univ (fun i _ => hr i)]
  simp_rw [fun i => integral_finsetSum Finset.univ (fun k _ => hi i k)]

variable [Fintype I] {X : (Fin m ↪ I) → Ω → ℝ}

/-- The first tuple has a label missing from the second. -/
def Missing (i k : Fin m ↪ I) : Prop := ∃ j, ∀ l, i j ≠ k l

omit [Fintype I] in
theorem aligned_missing (p : Part I b) (t : Fin m ↪ B) (i k : Aligned p.val t)
    (h : i ≠ k) : Missing i.val k.val := by
  by_contra hn
  unfold Missing at hn
  push Not at hn
  apply h
  apply Subtype.ext
  ext j
  obtain ⟨l, he⟩ := hn j
  have hj : j = l := t.injective
    ((i.property j).symm.trans ((congrArg p.val he).trans (k.property l)))
  exact hj.symm ▸ he

/-- The split retains one ordering per support. No symmetry is needed. -/
theorem split_diagonal (p : Part I b) (t : Fin m ↪ B)
    (hl : ∀ i, MemLp (X i) 2 μ) (hz : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (ho : ∀ i k, Missing i k → (∫ ω, X i ω * X k ω ∂μ) = 0) :
    variance (fun ω => split p t (fun i => X i ω)) μ =
      (∑ i : Aligned p.val t, ∫ ω, X i.val ω ^ 2 ∂μ) / ((∏ j, b (t j) : ℕ) : ℝ)^2 := by
  have e := variance_mean (X := fun i : Aligned p.val t => X i.val)
    (fun i => hl i.val) (fun i => hz i.val)
  unfold avg at e
  rw [aligned_card] at e
  refine e.trans (congrArg (fun z : ℝ => z / ((∏ j, b (t j) : ℕ) : ℝ)^2) ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp only [sq]
  · exact fun k _ hk => ho i.val k.val (aligned_missing p t i k hk.symm)
  · simp

omit [Fintype I] in
theorem off_orbit (i k : Fin m ↪ I)
    (hn : k ∉ Set.range (fun e : Equiv.Perm (Fin m) => e.toEmbedding.trans i)) :
    Missing k i := by
  by_contra h
  unfold Missing at h
  push Not at h
  choose f hf using h
  have hin : Function.Injective f := fun a b eq =>
    k.injective ((hf a).trans ((congrArg i eq).trans (hf b).symm))
  exact hn ⟨Equiv.ofBijective f ⟨hin, Finite.surjective_of_injective hin⟩,
    Function.Embedding.ext fun j => (hf j).symm⟩

/-- With label-dependent kernels every ordering of a shared support contributes. -/
theorem full_orbits (hl : ∀ i, MemLp (X i) 2 μ) (hz : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (ho : ∀ i k, Missing i k → (∫ ω, X i ω * X k ω ∂μ) = 0) :
    variance (fun ω => full (fun i => X i ω)) μ =
      (∑ i, ∑ e : Equiv.Perm (Fin m), ∫ ω, X i ω * X (e.toEmbedding.trans i) ω ∂μ) /
        (Fintype.card (Fin m ↪ I) : ℝ)^2 := by
  refine (variance_mean hl hz).trans (congrArg
    (fun z : ℝ => z / (Fintype.card (Fin m ↪ I) : ℝ)^2) ?_)
  refine Finset.sum_congr rfl fun i _ => Eq.symm ?_
  refine Fintype.sum_of_injective (fun e : Equiv.Perm (Fin m) => e.toEmbedding.trans i)
    ?_ _ _ ?_ (fun e => rfl)
  · intro e f h
    apply Equiv.ext
    intro j
    apply i.injective
    exact congrArg (fun k : Fin m ↪ I => k j) h
  · intro k hk
    simp_rw [mul_comm (X i _)]
    exact ho k i (off_orbit i k hk)

theorem split_common (p : Part I b) (t : Fin m ↪ B) (hb : ∀ j, 0 < b (t j))
    (hl : ∀ i, MemLp (X i) 2 μ) (hz : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (ho : ∀ i k, Missing i k → (∫ ω, X i ω * X k ω ∂μ) = 0)
    {q : ℝ} (hq : ∀ i, (∫ ω, X i ω ^ 2 ∂μ) = q) :
    variance (fun ω => split p t (fun i => X i ω)) μ = q / (∏ j, b (t j) : ℕ) := by
  have hp : 0 < ((∏ j, b (t j) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos (fun j _ => hb j))
  rw [split_diagonal p t hl hz ho]
  simp only [hq, Finset.sum_const, Finset.card_univ, aligned_card, nsmul_eq_mul]
  field_simp

theorem full_symmetric (hn : m ≤ Fintype.card I)
    (hl : ∀ i, MemLp (X i) 2 μ) (hz : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (ho : ∀ i k, Missing i k → (∫ ω, X i ω * X k ω ∂μ) = 0)
    {q : ℝ} (hq : ∀ i, (∫ ω, X i ω ^ 2 ∂μ) = q)
    (hs : ∀ i (e : Equiv.Perm (Fin m)), ∀ᵐ ω ∂μ, X (e.toEmbedding.trans i) ω = X i ω) :
    variance (fun ω => full (fun i => X i ω)) μ = q / (Fintype.card I).choose m := by
  have h (i : Fin m ↪ I) (e : Equiv.Perm (Fin m)) :
      (∫ ω, X i ω * X (e.toEmbedding.trans i) ω ∂μ) = q := by
    refine Eq.trans (integral_congr_ae ?_) (hq i)
    filter_upwards [hs i e] with ω he
    simp only [he, sq]
  have hc : 0 < (((Fintype.card I).choose m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hf : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [full_orbits hl hz ho]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_embedding_eq, Nat.descFactorial_eq_factorial_mul_choose, nsmul_eq_mul,
    Nat.cast_mul]
  field_simp

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]

abbrev sample (I : Type*) [Fintype I] (ν : Measure S) := Measure.pi (fun _ : I => ν)

theorem project {J : Type*} [Fintype J] (i : J ↪ I) :
    MeasurePreserving (fun x : I → S => x ∘ i) (sample I ν) (sample J ν) := by
  have hi : iIndepFun (fun a : I => fun x : I → S => x a) (sample I ν) :=
    iIndepFun_pi (μ := fun _ => ν) (X := fun _ => id) (fun _ => aemeasurable_id)
  refine ⟨Measurable.of_eval (fun j => measurable_pi_apply (i j)), ?_⟩
  have h := (hi.precomp i.injective).map_fun_eq_pi_map
    (fun j => (measurable_pi_apply (i j)).aemeasurable)
  refine h.trans (congrArg (fun Q : J → Measure S => Measure.pi Q) ?_)
  exact funext (fun j => (measurePreserving_eval (fun _ : I => ν) (i j)).map_eq)

def refresh (a : I) (z : (I → S) × S) (k : I) : S := if k = a then z.2 else z.1 k

/-- Resampling one coordinate leaves the product law unchanged. -/
theorem refresh_law (a : I) :
    MeasurePreserving (refresh a) ((sample I ν).prod ν) (sample I ν) := by
  let r : I ↪ Option I := ⟨fun k => if k = a then none else some k, by
    intro k l h
    by_cases hk : k = a <;> by_cases hl : l = a <;> simp_all⟩
  let e := (MeasurableEquiv.piOptionEquivProd (fun _ : Option I => S)).symm
  have he : MeasurePreserving e ((sample I ν).prod ν) (sample (Option I) ν) :=
    ⟨e.measurable, Measure.pi_map_piOptionEquivProd (fun _ => ν)⟩
  have h : refresh (S := S) a = (fun x : Option I → S => x ∘ r) ∘ e := by
    ext z k
    change (if k = a then z.2 else z.1 k) = e z (if k = a then none else some k)
    by_cases hk : k = a <;> simp only [hk, ↓reduceIte] <;> rfl
  rw [h]
  exact (project r).comp he

omit [IsProbabilityMeasure μ] in
private theorem transfer {T : Type*} [MeasurableSpace T] {ρ : Measure T}
    {u : Ω → T} (hu : AEMeasurable u μ) (hu' : μ.map u = ρ)
    {f : T → ℝ} (hf : Integrable f ρ) :
    (∫ ω, f (u ω) ∂μ) = ∫ x, f x ∂ρ := by
  subst ρ
  exact (integral_map hu hf.1).symm

variable {r : ℕ}

/-- Integrate out a label absent from the multiplier. Taking the multiplier to be
one handles the mean, and taking it to be a second kernel handles cross terms. -/
theorem kill_slot (i : Fin (r+1) ↪ I) (j : Fin (r+1))
    {h : (Fin (r+1) → S) → ℝ} (hz : SlotZero (fun _ => ν) h)
    (g : (I → S) → ℝ)
    (hg : ∀ (x : I → S) (y : S), g (refresh (i j) (x,y)) = g x)
    (hi : Integrable (fun x : I → S => h (x ∘ i) * g x) (sample I ν)) :
    (∫ x : I → S, h (x ∘ i) * g x ∂sample I ν) = 0 := by
  let F (x : I → S) := h (x ∘ i) * g x
  let u := refresh (S := S) (i j)
  let k := j.succAboveEmb.trans i
  have hu : MeasurePreserving u ((sample I ν).prod ν) (sample I ν) := refresh_law _
  have hi' : Integrable (F ∘ u) ((sample I ν).prod ν) := (hu.integrable_comp hi.1).2 hi
  change (∫ x, F x ∂sample I ν) = 0
  rw [← transfer (f := F) hu.measurable.aemeasurable hu.map_eq hi, integral_prod (fun z => F (u z)) hi']
  apply integral_eq_zero_of_ae
  filter_upwards [(project (ν := ν) k).quasiMeasurePreserving.ae (hz j)] with x hx
  have he (y : S) : F (u (x,y)) = h (j.insertNth y (x ∘ k)) * g x := by
    unfold F u
    rw [hg]
    apply congrArg (fun z => h z * g x)
    apply Fin.eq_insertNth_iff.mpr
    refine ⟨by simp [refresh], funext fun l => ?_⟩
    change refresh (i j) (x,y) (i (j.succAbove l)) = x (i (j.succAbove l))
    exact ite_eq_right (fun h' => j.succAbove_ne l (i.injective h'))
  simp only [he, integral_mul_const]
  change (∫ y, h (j.insertNth y (x ∘ k)) ∂ν) = 0 at hx
  rw [hx, zero_mul, Pi.zero_apply]

def evalAt (H : (Fin m ↪ I) → (Fin m → S) → ℝ) (i : Fin m ↪ I) (x : I → S) :=
  H i (x ∘ i)

/-- Product-law centering and orthogonality for arbitrary tuple-indexed kernels. -/
theorem product_moments
    {H : (Fin (r+1) ↪ I) → (Fin (r+1) → S) → ℝ}
    (hl : ∀ i, MemLp (H i) 2 (sample (Fin (r+1)) ν))
    (hz : ∀ i, SlotZero (fun _ => ν) (H i)) :
    (∀ i, MemLp (evalAt H i) 2 (sample I ν)) ∧
    (∀ i, (∫ x, evalAt H i x ∂sample I ν) = 0) ∧
    (∀ i k, Missing i k → (∫ x, evalAt H i x * evalAt H k x ∂sample I ν) = 0) := by
  have hp (i) : MemLp (evalAt H i) 2 (sample I ν) :=
    (hl i).comp_measurePreserving (project i)
  refine ⟨hp, fun i => ?_, fun i k h => ?_⟩
  · have hi : Integrable (fun x : I → S => H i (x ∘ i) * 1) (sample I ν) := by
      simp only [mul_one]
      exact (hp i).integrable (by norm_num)
    simpa only [mul_one, evalAt] using kill_slot i 0 (hz i) (fun _ => 1) (fun _ _ => rfl) hi
  · obtain ⟨j, hj⟩ := h
    refine kill_slot i j (hz i) (evalAt H k) ?_ ((hp i).integrable_mul (hp k))
    intro x y
    exact congrArg (H k) (funext fun l => ite_eq_right (hj l).symm)

variable {O : I → Ω → S}

omit [IsProbabilityMeasure μ] in
/-- The common law is explicit so that the second moment and centering use
exactly the same finite product measure. -/
theorem iid_moments
    (hind : iIndepFun O μ) (hmeas : ∀ i, AEMeasurable (O i) μ)
    (hlaw : ∀ i, μ.map (O i) = ν)
    {H : (Fin (r+1) ↪ I) → (Fin (r+1) → S) → ℝ}
    (hl : ∀ i, MemLp (H i) 2 (sample (Fin (r+1)) ν))
    (hz : ∀ i, SlotZero (fun _ => ν) (H i)) :
    let X := fun i ω => evalAt H i (fun a => O a ω)
    (∀ i, MemLp (X i) 2 μ) ∧
    (∀ i, (∫ ω, X i ω ∂μ) = 0) ∧
    (∀ i k, Missing i k → (∫ ω, X i ω * X k ω ∂μ) = 0) ∧
    (∀ i, (∫ ω, X i ω ^ 2 ∂μ) = ∫ x, H i x ^ 2 ∂sample (Fin (r+1)) ν) := by
  let u := fun ω a => O a ω
  have hu : AEMeasurable u μ := AEMeasurable.of_eval hmeas
  have law : μ.map u = sample I ν := by
    exact (hind.map_fun_eq_pi_map hmeas).trans
      (congrArg (fun Q : I → Measure S => Measure.pi Q) (funext hlaw))
  obtain ⟨hp, hc, ho⟩ := product_moments hl hz
  refine ⟨fun i => ?_, fun i => ?_, fun i k h => ?_, fun i => ?_⟩
  · have hv : MemLp (evalAt H i) 2 (μ.map u) := law.symm ▸ hp i
    exact (memLp_map_measure_iff hv.aestronglyMeasurable hu).mp hv
  · exact (transfer hu law ((hp i).integrable (by norm_num))).trans (hc i)
  · exact (transfer (f := fun x => evalAt H i x * evalAt H k x) hu law
      ((hp i).integrable_mul (hp k))).trans (ho i k h)
  · exact (transfer hu law (hp i).integrable_sq).trans
      (transfer (f := fun x => H i x ^ 2) (project (ν := ν) i).measurable.aemeasurable
        (project i).map_eq (hl i).integrable_sq)

/-- With tuple-dependent kernels, retain the full within-support cross moments
and the split's separate second moments. -/
theorem iid_labelled (p : Part I b) (t : Fin (r+1) ↪ B)
    (hind : iIndepFun O μ) (hmeas : ∀ i, AEMeasurable (O i) μ)
    (hlaw : ∀ i, μ.map (O i) = ν)
    {H : (Fin (r+1) ↪ I) → (Fin (r+1) → S) → ℝ}
    (hl : ∀ i, MemLp (H i) 2 (sample (Fin (r+1)) ν))
    (hz : ∀ i, SlotZero (fun _ => ν) (H i)) :
    let X := fun i ω => H i (fun j => O (i j) ω)
    variance (fun ω => full (fun i => X i ω)) μ =
      (∑ i, ∑ e : Equiv.Perm (Fin (r+1)), ∫ ω, X i ω * X (e.toEmbedding.trans i) ω ∂μ) /
        (Fintype.card (Fin (r+1) ↪ I) : ℝ)^2 ∧
    variance (fun ω => split p t (fun i => X i ω)) μ =
      (∑ i : Aligned p.val t, ∫ x, H i.val x ^ 2 ∂sample (Fin (r+1)) ν) /
        ((∏ j, b (t j) : ℕ) : ℝ)^2 := by
  obtain ⟨ha, hc, ho, hq⟩ := iid_moments hind hmeas hlaw hl hz
  refine ⟨full_orbits ha hc ho, (split_diagonal p t ha hc ho).trans ?_⟩
  exact congrArg (fun z : ℝ => z / ((∏ j, b (t j) : ℕ) : ℝ)^2)
    (Finset.sum_congr rfl fun i _ => hq i.val)

/-- Every fixed split has the same closed form for a common kernel, even without symmetry. -/
theorem iid_split (p : Part I b) (t : Fin (r+1) ↪ B) (hb : ∀ j, 0 < b (t j))
    (hind : iIndepFun O μ) (hmeas : ∀ i, AEMeasurable (O i) μ)
    (hlaw : ∀ i, μ.map (O i) = ν)
    {h : (Fin (r+1) → S) → ℝ} (hl : MemLp h 2 (sample (Fin (r+1)) ν))
    (hz : SlotZero (fun _ => ν) h) :
    variance (fun ω => statistic p t h (fun a => O a ω)) μ =
      (∫ x, h x ^ 2 ∂sample (Fin (r+1)) ν) / (∏ j, b (t j) : ℕ) := by
  obtain ⟨ha, hc, ho, hq⟩ := iid_moments hind hmeas hlaw (H := fun _ => h)
    (fun _ => hl) (fun _ => hz)
  exact split_common p t hb ha hc ho hq

/-- The two canonical variances. Only the selected blocks have to be nonempty. -/
theorem iid_exact (hn : r+1 ≤ Fintype.card I)
    (p : Part I b) (t : Fin (r+1) ↪ B) (hb : ∀ j, 0 < b (t j))
    (hind : iIndepFun O μ) (hmeas : ∀ i, AEMeasurable (O i) μ)
    (hlaw : ∀ i, μ.map (O i) = ν)
    {h : (Fin (r+1) → S) → ℝ} (hl : MemLp h 2 (sample (Fin (r+1)) ν))
    (hz : SlotZero (fun _ => ν) h)
    (hs : ∀ e : Equiv.Perm (Fin (r+1)), ∀ᵐ x ∂sample (Fin (r+1)) ν, h (x ∘ e) = h x) :
    variance (fun ω => full (fun i : Fin (r+1) ↪ I => h (fun j => O (i j) ω))) μ =
      (∫ x, h x ^ 2 ∂sample (Fin (r+1)) ν) / (Fintype.card I).choose (r+1) ∧
    variance (fun ω => statistic p t h (fun a => O a ω)) μ =
      (∫ x, h x ^ 2 ∂sample (Fin (r+1)) ν) / (∏ j, b (t j) : ℕ) := by
  refine ⟨?_, iid_split p t hb hind hmeas hlaw hl hz⟩
  obtain ⟨ha, hc, ho, hq⟩ := iid_moments hind hmeas hlaw (H := fun _ => h)
    (fun _ => hl) (fun _ => hz)
  refine full_symmetric hn ha hc ho hq ?_
  intro i e
  let u := fun ω j => O (i j) ω
  have hu : AEMeasurable u μ := AEMeasurable.of_eval (fun j => hmeas (i j))
  have law : μ.map u = sample (Fin (r+1)) ν :=
    ((hind.precomp i.injective).map_fun_eq_pi_map (fun j => hmeas (i j))).trans
      (congrArg (fun Q : Fin (r+1) → Measure S => Measure.pi Q) (funext fun j => hlaw (i j)))
  have he : ∀ᵐ x ∂μ.map u, h (x ∘ e) = h x := by rw [law]; exact hs e
  exact ae_of_ae_map hu he

/-- The variance multiplier is valid even when both variances vanish. -/
theorem iid_cost (hn : r+1 ≤ Fintype.card I)
    (p : Part I b) (t : Fin (r+1) ↪ B) (hb : ∀ j, 0 < b (t j))
    (hind : iIndepFun O μ) (hmeas : ∀ i, AEMeasurable (O i) μ)
    (hlaw : ∀ i, μ.map (O i) = ν)
    {h : (Fin (r+1) → S) → ℝ} (hl : MemLp h 2 (sample (Fin (r+1)) ν))
    (hz : SlotZero (fun _ => ν) h)
    (hs : ∀ e : Equiv.Perm (Fin (r+1)), ∀ᵐ x ∂sample (Fin (r+1)) ν, h (x ∘ e) = h x) :
    variance (fun ω => statistic p t h (fun a => O a ω)) μ =
      ((Fintype.card I).choose (r+1) : ℝ) / (∏ j, b (t j) : ℕ) *
      variance (fun ω => full (fun i : Fin (r+1) ↪ I => h (fun j => O (i j) ω))) μ := by
  obtain ⟨hf, hsplit⟩ := iid_exact hn p t hb hind hmeas hlaw hl hz hs
  rw [hf, hsplit]
  have hc : 0 < ((Fintype.card I).choose (r+1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hp : 0 < ((∏ j, b (t j) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos (fun j _ => hb j))
  field_simp

theorem order_two_factor {n : ℕ} (hn : 2 ≤ n) (b : B → ℕ) (t : Fin 2 ↪ B) :
    (n.choose 2 : ℝ) / (∏ j, b (t j) : ℕ) =
      (n : ℝ) * (n - 1) / (2 * b (t 0) * b (t 1)) := by
  have hc : (n - 1) * n = 2 * n.choose 2 := by
    simpa [Nat.descFactorial_succ, Nat.factorial] using
      Nat.descFactorial_eq_factorial_mul_choose n 2
  have h : ((n : ℝ) - 1) * n = 2 * (n.choose 2 : ℝ) := by
    have h' := congrArg (Nat.cast : ℕ → ℝ) hc
    simpa only [Nat.cast_mul, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one, Nat.cast_ofNat]
      using h'
  rw [Fin.prod_univ_two, Nat.cast_mul, mul_comm (n : ℝ), h, mul_assoc]
  exact (mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)).symm

/-- Two equal blocks exhausting the labels. -/
theorem halves_factor {n : ℕ} (hn : 2 ≤ n) (b : B → ℕ) (t : Fin 2 ↪ B)
    (heq : b (t 0) = b (t 1)) (hall : b (t 0) + b (t 1) = n) :
    (n.choose 2 : ℝ) / (∏ j, b (t j) : ℕ) = 2 * (n - 1 : ℝ) / n := by
  rw [order_two_factor hn b t, ← heq, ← hall, ← heq, Nat.cast_add]
  have hp : 0 < (b (t 0) : ℝ) := Nat.cast_pos.mpr (by omega)
  field_simp
  ring

/-- The existing reversed order selects blocks of sizes 3 and 2, leaving one
of six observations unused. -/
theorem reversed_factor :
    ((Fintype.card (Fin 6)).choose 2 : ℝ) / (∏ j, Test.sizes (Test.reversed j) : ℕ) = 5/2 := by
  have hd : ∏ j, Test.sizes (Test.reversed j) = 6 := by decide
  rw [hd, Fintype.card_fin, show Nat.choose 6 2 = 15 by decide]
  norm_num

theorem iid_halves (hn : 2 ≤ Fintype.card I) (p : Part I b) (t : Fin 2 ↪ B)
    (hb : ∀ j, 0 < b (t j)) (heq : b (t 0) = b (t 1))
    (hall : b (t 0) + b (t 1) = Fintype.card I)
    (hind : iIndepFun O μ) (hmeas : ∀ i, AEMeasurable (O i) μ)
    (hlaw : ∀ i, μ.map (O i) = ν)
    {h : (Fin 2 → S) → ℝ} (hl : MemLp h 2 (sample (Fin 2) ν))
    (hz : SlotZero (n := 1) (fun _ => ν) h)
    (hs : ∀ e : Equiv.Perm (Fin 2), ∀ᵐ x ∂sample (Fin 2) ν, h (x ∘ e) = h x) :
    variance (fun ω => statistic p t h (fun a => O a ω)) μ =
      2 * (Fintype.card I - 1 : ℝ) / Fintype.card I *
      variance (fun ω => full (fun i : Fin 2 ↪ I => h (fun j => O (i j) ω))) μ := by
  rw [← halves_factor hn b t heq hall]
  exact iid_cost (r := 1) hn p t hb hind hmeas hlaw hl hz hs

theorem iid_reversed {Y : Fin 6 → Ω → S} (p : Part (Fin 6) Test.sizes)
    (hind : iIndepFun Y μ) (hmeas : ∀ i, AEMeasurable (Y i) μ)
    (hlaw : ∀ i, μ.map (Y i) = ν)
    {h : (Fin 2 → S) → ℝ} (hl : MemLp h 2 (sample (Fin 2) ν))
    (hz : SlotZero (n := 1) (fun _ => ν) h)
    (hs : ∀ e : Equiv.Perm (Fin 2), ∀ᵐ x ∂sample (Fin 2) ν, h (x ∘ e) = h x) :
    variance (fun ω => statistic p Test.reversed h (fun a => Y a ω)) μ =
      5/2 * variance (fun ω => full (fun i : Fin 2 ↪ Fin 6 => h (fun j => Y (i j) ω))) μ := by
  rw [← reversed_factor]
  exact iid_cost (r := 1) (by decide) p Test.reversed (by decide) hind hmeas hlaw hl hz hs

end SomeBounds.Decoupling.FixedPartition.Canonical
