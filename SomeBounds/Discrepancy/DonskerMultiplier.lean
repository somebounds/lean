import SomeBounds.EmpiricalProcess.DonskerEmpiricalProcess
import SomeBounds.Chaining.GenericChaining.Width

/-!
# The Gaussian multiplier bridge from van der Vaart and Wellner (1996)

This module proves the Gaussian multiplier outer-mean bound used by the Donsker
hereditary discrepancy theorems, following van der Vaart and Wellner (1996),
*Weak Convergence and Empirical Processes*, §§2.3 and 2.9:

* Product-coordinate perfection of finite prefixes on `Measure.infinitePi (fun _ : ℕ => Q)`
  (and on finite coordinate subsets of `Measure.pi`).
* Outer-probability Lévy maximal inequality (Proposition A.1.2) and
  Hoffmann–Jørgensen `p = 1` inequality (Proposition A.1.5 / Lemma 2.3.11) on the
  symmetrized product law `(Q.prod Q)^n`, using measurable covers (`toMeasurable`)
  with no separability or `Pointwise` hypothesis on the function class.
* Desymmetrization of a pointwise measurable majorant via Fubini on `Q^m × Q^m`.
* Symmetric Gaussian multiplier inequality (Lemma 2.9.1) via exact Abel summation
  over order-statistic regions on `Q^n × stdGaussianPi n`, using only the fourth
  moment of `gaussianReal 0 1`.
* Centering split from the uncentered `L²(Q)` increment `(∫ z, (f a z - f b z)^2 ∂Q) ≤ δ^2`
  (Corollary 2.9.4) and pullback of the joint measurable majorant along any `IID P Q Z` sample map.
* An explicit arbitrary-space corollary when `DonskerEmpiricalProcess.Pointwise f`
  is assumed alongside the `L²(Q)` envelope.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal NNReal RealInnerProductSpace
open DonskerEmpiricalProcess (IID Donsker Pointwise process rhoSq)
open FoML.ToMathlib (stdGaussianPi measurePreserving_eval_stdGaussianPi
  memLp_eval_stdGaussianPi integrable_eval_stdGaussianPi integral_sq_linear_stdGaussianPi
  memLp_linear_stdGaussianPi)

namespace SomeBounds.Discrepancy.DonskerColoring

variable {Ω E A : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
variable {P : Measure Ω} {Q : Measure E} {Z : ℕ → Ω → E} {f : A → E → ℝ} {F : E → ℝ}

/-! ## Product-coordinate laws and perfection of projections -/

/-- The `n`-fold product law `Q^{\otimes n}` on `Fin n → E`. -/
abbrev prodLaw (Q : Measure E) (n : ℕ) : Measure (Fin n → E) :=
  Measure.pi fun _ : Fin n => Q

/-- The first `n` observations of a sample `Z : ℕ → Ω → E`. -/
def sampleRow (Z : ℕ → Ω → E) (n : ℕ) (ω : Ω) (j : Fin n) : E :=
  Z j ω

lemma measurePreserving_sampleRow (iid : IID P Q Z) (n : ℕ) :
    MeasurePreserving (sampleRow Z n) P (prodLaw Q n) := by
  let : IsProbabilityMeasure P := iid.probability
  let : IsProbabilityMeasure Q := iid.obsProbability
  refine ⟨Measurable.of_eval fun i : Fin n => (iid.law i).measurable, ?_⟩
  have h : iIndepFun (fun j : Fin n => Z j) P :=
    iid.indep.precomp (g := Fin.val) Fin.val_injective
  change Measure.map (fun ω (j : Fin n) => Z j ω) P = Measure.pi fun _ : Fin n => Q
  simpa only [fun j => (iid.law j).map_eq] using
    h.map_fun_eq_pi_map (fun j : Fin n => (iid.law j).aemeasurable)

private lemma mp_integral_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {φ : α → β} (mp : MeasurePreserving φ μ ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    (∫ x, g (φ x) ∂μ) = ∫ y, g y ∂ν := by
  rw [← mp.map_eq, integral_map mp.aemeasurable (by rw [mp.map_eq]; exact hg)]

/-- Canonical i.i.d. coordinate projections on `(ℕ → E, Q^ℕ)`. -/
theorem canonicalIID [IsProbabilityMeasure Q] :
    IID (Measure.infinitePi fun _ : ℕ => Q) Q (fun i x => x i) where
  probability := inferInstance
  obsProbability := inferInstance
  indep := iIndepFun_infinitePi (P := fun _ : ℕ => Q) (X := fun _ ω => ω) (fun _ => measurable_id)
  law i := measurePreserving_eval_infinitePi (fun _ : ℕ => Q) i

/-- Outer measure of a cylinder `Prod.fst ⁻¹' S` equals `μ S` on a probability product
(perfection of coordinate projections, vdV–W §1.2). -/
private lemma outer_measure_preimage_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (S : Set α) : (μ.prod ν) (Prod.fst ⁻¹' S) = μ S := by
  apply le_antisymm
  · calc (μ.prod ν) (Prod.fst ⁻¹' S)
        ≤ (μ.prod ν) (Prod.fst ⁻¹' toMeasurable μ S) :=
          measure_mono (Set.preimage_mono (subset_toMeasurable μ S))
      _ = μ (toMeasurable μ S) :=
          measurePreserving_fst.measure_preimage (measurableSet_toMeasurable μ S).nullMeasurableSet
      _ = μ S := measure_toMeasurable S
  · let U := toMeasurable (μ.prod ν) (Prod.fst ⁻¹' S)
    have mU : MeasurableSet U := measurableSet_toMeasurable _ _
    have hsub : Prod.fst ⁻¹' S ⊆ U := subset_toMeasurable _ _
    let W : Set α := {a | ν (Prod.mk a ⁻¹' U) = 1}
    have mW : MeasurableSet W :=
      (measurable_measure_prodMk_left mU) (measurableSet_singleton 1)
    have hSW : S ⊆ W := by
      intro a ha
      have huniv : Prod.mk a ⁻¹' U = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun b => hsub ha
      simp [W, huniv]
    calc μ S
        ≤ μ W := measure_mono hSW
      _ = ∫⁻ _ in W, (1 : ℝ≥0∞) ∂μ := by simp
      _ = ∫⁻ a in W, ν (Prod.mk a ⁻¹' U) ∂μ :=
          setLIntegral_congr_fun mW fun a ha => ha.symm
      _ ≤ ∫⁻ a, ν (Prod.mk a ⁻¹' U) ∂μ := setLIntegral_le_lintegral _ _
      _ = (μ.prod ν) U := (Measure.prod_apply mU).symm
      _ = (μ.prod ν) (Prod.fst ⁻¹' S) := measure_toMeasurable _

private lemma outer_measure_preimage_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (S : Set β) : (μ.prod ν) (Prod.snd ⁻¹' S) = ν S := by
  have hswap : MeasurePreserving Prod.swap (μ.prod ν) (ν.prod μ) := Measure.measurePreserving_swap
  have heq : (μ.prod ν) (Prod.snd ⁻¹' S) = (ν.prod μ) (Prod.fst ⁻¹' S) := by
    rw [← hswap.measure_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding]
    rfl
  rw [heq, outer_measure_preimage_fst]

private lemma outer_measure_preimage_of_equiv_fst {γ α β : Type*}
    [MeasurableSpace γ] [MeasurableSpace α] [MeasurableSpace β]
    {ρ : Measure γ} {μ : Measure α} {ν : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (e : γ ≃ᵐ α × β) (he : MeasurePreserving e ρ (μ.prod ν)) (S : Set α) :
    ρ ((Prod.fst ∘ e) ⁻¹' S) = μ S := by
  rw [Set.preimage_comp, he.measure_preimage_emb e.measurableEmbedding, outer_measure_preimage_fst]

private lemma outer_measure_preimage_of_equiv_snd {γ α β : Type*}
    [MeasurableSpace γ] [MeasurableSpace α] [MeasurableSpace β]
    {ρ : Measure γ} {μ : Measure α} {ν : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (e : γ ≃ᵐ α × β) (he : MeasurePreserving e ρ (μ.prod ν)) (S : Set β) :
    ρ ((Prod.snd ∘ e) ⁻¹' S) = ν S := by
  rw [Set.preimage_comp, he.measure_preimage_emb e.measurableEmbedding, outer_measure_preimage_snd]

/-- Measurable splitting of `ℕ → E` into its prefix `Fin n → E` and shifted tail `ℕ → E`. -/
private def splitPrefix (E : Type*) [MeasurableSpace E] (n : ℕ) :
    (ℕ → E) ≃ᵐ (Fin n → E) × (ℕ → E) where
  toFun x := (fun j : Fin n => x j.val, fun k : ℕ => x (n + k))
  invFun p k := if h : k < n then p.1 ⟨k, h⟩ else p.2 (k - n)
  left_inv x := by
    funext k
    by_cases h : k < n
    · simp [h]
    · have hk : n + (k - n) = k := by omega
      simp [h, hk]
  right_inv p := by
    ext j
    · simp [j.isLt]
    · have h : ¬ (n + j < n) := by omega
      simp [h]
  measurable_toFun :=
    (Measurable.of_eval fun j => measurable_pi_apply j.val).prodMk
      (Measurable.of_eval fun k => measurable_pi_apply (n + k))
  measurable_invFun := by
    refine Measurable.of_eval fun k => ?_
    change Measurable fun p : (Fin n → E) × (ℕ → E) =>
      if h : k < n then p.1 ⟨k, h⟩ else p.2 (k - n)
    by_cases h : k < n
    · simp only [h, ↓reduceDIte]
      exact (measurable_pi_apply (⟨k, h⟩ : Fin n)).comp measurable_fst
    · simp only [h, ↓reduceDIte]
      exact (measurable_pi_apply (k - n)).comp measurable_snd

private lemma measurePreserving_splitPrefix [IsProbabilityMeasure Q] (n : ℕ) :
    MeasurePreserving (splitPrefix E n) (Measure.infinitePi fun _ : ℕ => Q)
      ((prodLaw Q n).prod (Measure.infinitePi fun _ : ℕ => Q)) := by
  let e := splitPrefix E n
  let μ := (prodLaw Q n).prod (Measure.infinitePi fun _ : ℕ => Q)
  have hmap_symm : μ.map e.symm = Measure.infinitePi fun _ : ℕ => Q := by
    have : IsProbabilityMeasure (μ.map e.symm) :=
      ⟨by rw [Measure.map_apply e.symm.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    refine Measure.eq_infinitePi (fun _ : ℕ => Q) ?_
    intro s t ht
    let s₁ : Finset (Fin n) := univ.filter fun j => j.val ∈ s
    let s₂ : Finset ℕ := (s.filter fun k => n ≤ k).image (fun k => k - n)
    have hpre : e.symm ⁻¹' (Set.pi (↑s) t) =
        (Set.pi (↑s₁) fun j : Fin n => t j.val) ×ˢ (Set.pi (↑s₂) fun k : ℕ => t (n + k)) := by
      ext ⟨u, v⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, s₁, s₂,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, e, splitPrefix]
      constructor
      · intro h
        refine ⟨fun j hj => ?_, fun k hk => ?_⟩
        · simpa [j.isLt] using h j.val hj
        · obtain ⟨m, ⟨hm, hnm⟩, rfl⟩ := hk
          have h1 : ¬ (m < n) := by omega
          have h2 : n + (m - n) = m := by omega
          rw [h2]
          simpa [h1] using h m hm
      · rintro ⟨h1, h2⟩ k hk
        by_cases hkn : k < n
        · simpa [hkn] using h1 ⟨k, hkn⟩ hk
        · have hnk : n ≤ k := by omega
          have hk' : n + (k - n) = k := by omega
          have hmem : ∃ a, (a ∈ s ∧ n ≤ a) ∧ a - n = k - n := ⟨k, ⟨hk, hnk⟩, rfl⟩
          rw [← hk']
          simpa [hkn] using h2 (k - n) hmem
    have hmeas_cyl : MeasurableSet (Set.pi (↑s) t) :=
      MeasurableSet.pi s.countable_toSet fun i _ => ht i
    rw [Measure.map_apply e.symm.measurable hmeas_cyl, hpre, Measure.prod_prod]
    have hpi1 : (prodLaw Q n) (Set.pi (↑s₁) fun j : Fin n => t j.val) =
        ∏ j ∈ s₁, Q (t j.val) := by
      rw [show Set.pi (↑s₁) (fun j : Fin n => t j.val) =
          Set.univ.pi (fun j : Fin n => if j ∈ s₁ then t j.val else Set.univ) by
        ext u; simp [Set.mem_pi]]
      rw [Measure.pi_pi]
      rw [← Finset.prod_filter_mul_prod_filter_not univ (fun j : Fin n => j ∈ s₁)]
      have hnot : ∏ j ∈ univ.filter (fun j : Fin n => j ∉ s₁),
          Q (if j ∈ s₁ then t j.val else Set.univ) = 1 := by
        apply Finset.prod_eq_one
        intro j hj
        have : j ∉ s₁ := (Finset.mem_filter.mp hj).2
        simp [this]
      rw [hnot, mul_one]
      have hfilt : univ.filter (fun j : Fin n => j ∈ s₁) = s₁ := by
        ext j; simp
      rw [hfilt]
      exact Finset.prod_congr rfl fun j hj => by simp [hj]
    have hpi2 : (Measure.infinitePi fun _ : ℕ => Q) (Set.pi (↑s₂) fun k : ℕ => t (n + k)) =
        ∏ k ∈ s₂, Q (t (n + k)) :=
      Measure.infinitePi_pi (fun _ : ℕ => Q) fun k _ => ht (n + k)
    rw [hpi1, hpi2]
    have hsplit : ∏ i ∈ s, Q (t i) =
        (∏ i ∈ s.filter (fun k => k < n), Q (t i)) *
        (∏ i ∈ s.filter (fun k => ¬ k < n), Q (t i)) :=
      (Finset.prod_filter_mul_prod_filter_not s (fun k => k < n) (fun i => Q (t i))).symm
    rw [hsplit]
    congr 1
    · refine Finset.prod_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro k hk
        obtain ⟨hks, hkn⟩ := Finset.mem_filter.mp hk
        exact ⟨⟨k, hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hks⟩, rfl⟩
      · intro _ _; rfl
    · refine Finset.prod_bij (fun k _ => n + k) ?_ ?_ ?_ ?_
      · intro k hk
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
        obtain ⟨hms, hnm⟩ := Finset.mem_filter.mp hm
        have hmk : n + (m - n) = m := by omega
        rw [hmk]
        exact Finset.mem_filter.mpr ⟨hms, by omega⟩
      · intro k₁ _ k₂ _ h; omega
      · intro m hm
        obtain ⟨hms, hmn⟩ := Finset.mem_filter.mp hm
        refine ⟨m - n, Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨hms, by omega⟩, rfl⟩, ?_⟩
        omega
      · intro _ _; rfl
  refine ⟨e.measurable, ?_⟩
  conv_lhs => rw [← hmap_symm]
  rw [Measure.map_map e.measurable e.symm.measurable]
  simp only [MeasurableEquiv.self_comp_symm, Measure.map_id]
  rfl

/-- Outer measure perfection of finite prefixes under `Measure.infinitePi (fun _ => Q)`. -/
theorem canonical_row_outer_eq [IsProbabilityMeasure Q] (n : ℕ) (S : Set (Fin n → E)) :
    (Measure.infinitePi fun _ : ℕ => Q) ((fun (x : ℕ → E) (j : Fin n) => x j.val) ⁻¹' S) =
      (prodLaw Q n) S :=
  outer_measure_preimage_of_equiv_fst (splitPrefix E n) (measurePreserving_splitPrefix n) S

/-- Any `IID P Q Z` sample inherits the `Donsker` property from the canonical product law `Q^ℕ`,
because `P (sampleRow Z n ⁻¹' S) ≤ (prodLaw Q n) S = (Q^ℕ) (prefix ⁻¹' S)` for every set `S`. -/
theorem donsker_of_canonical (iid : IID P Q Z)
    (d : Donsker (Measure.infinitePi fun _ : ℕ => Q) Q (fun i x => x i) f) :
    Donsker P Q Z f := by
  let : IsProbabilityMeasure P := iid.probability
  let : IsProbabilityMeasure Q := iid.obsProbability
  have hle (n : ℕ) (S : Set (Fin n → E)) :
      P.real (sampleRow Z n ⁻¹' S) ≤
        (Measure.infinitePi fun _ : ℕ => Q).real ((fun (x : ℕ → E) (j : Fin n) => x j.val) ⁻¹' S) := by
    have h1 : P (sampleRow Z n ⁻¹' S) ≤ (prodLaw Q n) S := by
      have mp := measurePreserving_sampleRow iid n
      calc P (sampleRow Z n ⁻¹' S)
          ≤ P (sampleRow Z n ⁻¹' toMeasurable (prodLaw Q n) S) :=
            measure_mono (Set.preimage_mono (subset_toMeasurable _ _))
        _ = (prodLaw Q n) (toMeasurable (prodLaw Q n) S) :=
            mp.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet
        _ = (prodLaw Q n) S := measure_toMeasurable S
    rw [← canonical_row_outer_eq (Q := Q) n S] at h1
    exact ENNReal.toReal_mono (measure_ne_top _ _) h1
  refine ⟨d.memLp, d.net, ?_, ?_⟩
  · intro η hη
    obtain ⟨C, hC, h⟩ := d.tight η hη
    refine ⟨C, hC, ?_⟩
    filter_upwards [h] with n hn
    let S : Set (Fin n → E) :=
      {x | ∃ i, C ≤ |(∑ j : Fin n, (f i (x j) - ∫ z, f i z ∂Q)) / √n|}
    exact (hle n S).trans_lt hn
  · intro ε hε η hη
    obtain ⟨δ, hδ, h⟩ := d.equicont ε hε η hη
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [h] with n hn
    let S : Set (Fin n → E) :=
      {x | ∃ i j, rhoSq Q f i j < δ ∧
        ε ≤ |(∑ k : Fin n, (f i (x k) - ∫ z, f i z ∂Q)) / √n -
             (∑ k : Fin n, (f j (x k) - ∫ z, f j z ∂Q)) / √n|}
    exact (hle n S).trans_lt hn

/-! ## Outer-probability Lévy and Hoffmann–Jørgensen (`p = 1`) inequalities -/

section OuterHJ

variable {B Z : Type*} [MeasurableSpace Z]

/-- Coordinates `< k` in `Fin n`. -/
private def prefixSet (n k : ℕ) : Finset (Fin n) :=
  univ.filter fun j => j.val < k

/-- Measure-preserving flip of coordinates outside `S` on `(E × E)^n`. -/
private def flipCompl {n : ℕ} (S : Finset (Fin n)) (x : Fin n → E × E) (j : Fin n) : E × E :=
  if j ∈ S then x j else (x j).swap

private lemma measurePreserving_flipCompl [IsProbabilityMeasure Q] {n : ℕ} (S : Finset (Fin n)) :
    MeasurePreserving (flipCompl S) (prodLaw (Q.prod Q) n) (prodLaw (Q.prod Q) n) := by
  have hfn : flipCompl (E := E) S =
      fun (x : Fin n → E × E) (j : Fin n) => (if j ∈ S then id else Prod.swap) (x j) := by
    funext x j; by_cases hj : j ∈ S <;> simp [flipCompl, hj]
  rw [hfn]
  refine measurePreserving_pi (fun _ : Fin n => Q.prod Q) (fun _ : Fin n => Q.prod Q)
    (f := fun j : Fin n => if j ∈ S then id else Prod.swap) fun j => ?_
  by_cases hj : j ∈ S
  · simp [hj, MeasurePreserving.id]
  · simp [hj, Measure.measurePreserving_swap]

/-- Unscaled symmetrized gap `g b (u, v) = h b u - h b v`. -/
private def symGap (h : B → E → ℝ) (b : B) (z : E × E) : ℝ :=
  h b z.1 - h b z.2

/-- Envelope `M_Z (u, v) = G u + G v` for `symGap`. -/
private def symEnv (G : E → ℝ) (z : E × E) : ℝ :=
  G z.1 + G z.2

omit [MeasurableSpace E] in
private lemma symGap_swap (h : B → E → ℝ) (b : B) (z : E × E) :
    symGap h b z.swap = -symGap h b z := by
  simp [symGap]

omit [MeasurableSpace E] in
private lemma symGap_abs_le {h : B → E → ℝ} {G : E → ℝ}
    (hb : ∀ b z, |h b z| ≤ G z) (b : B) (z : E × E) :
    |symGap h b z| ≤ symEnv G z :=
  (abs_sub _ _).trans (add_le_add (hb b z.1) (hb b z.2))

omit [MeasurableSpace E] in
private lemma symEnv_nonneg {G : E → ℝ} (hG0 : ∀ z, 0 ≤ G z) (z : E × E) :
    0 ≤ symEnv G z :=
  add_nonneg (hG0 z.1) (hG0 z.2)

private lemma symEnv_measurable {G : E → ℝ} (mG : Measurable G) :
    Measurable (symEnv G) :=
  (mG.comp measurable_fst).add (mG.comp measurable_snd)

private lemma symEnv_memLp [IsProbabilityMeasure Q] {G : E → ℝ} (hG : MemLp G 2 Q) :
    MemLp (symEnv G) 2 (Q.prod Q) :=
  (hG.comp_measurePreserving measurePreserving_fst).add
    (hG.comp_measurePreserving measurePreserving_snd)

/-- Maximum of a nonnegative envelope over `Fin n`. -/
private def maxEnv {n : ℕ} (M : Z → ℝ) (x : Fin n → Z) : ℝ :=
  ⨆ j : Fin n, M (x j)

private lemma measurable_maxEnv {n : ℕ} {M : Z → ℝ} (mM : Measurable M) :
    Measurable (maxEnv (n := n) M) :=
  Measurable.iSup fun j => mM.comp (measurable_pi_apply j)

omit [MeasurableSpace Z] in
private lemma le_maxEnv {n : ℕ} (M : Z → ℝ) (x : Fin n → Z) (j : Fin n) :
    M (x j) ≤ maxEnv M x :=
  le_ciSup (f := fun j : Fin n => M (x j)) (Set.finite_range _).bddAbove j

omit [MeasurableSpace Z] in
private lemma maxEnv_nonneg {n : ℕ} [NeZero n] {M : Z → ℝ} (hM : ∀ z, 0 ≤ M z) (x : Fin n → Z) :
    0 ≤ maxEnv M x :=
  (hM _).trans (le_maxEnv M x 0)

/-- Tail event for the unscaled partial sum over `S` exceeding `t`. -/
private def sumTail {n : ℕ} (h : B → E → ℝ) (S : Finset (Fin n)) (t : ℝ) :
    Set (Fin n → E × E) :=
  {x | ∃ b : B, t < |∑ j ∈ S, symGap h b (x j)|}

private def sumTailSub {n : ℕ} (h : B → E → ℝ) (p : Fin n → Prop) [DecidablePred p] (t : ℝ) :
    Set ({j : Fin n // p j} → E × E) :=
  {u | ∃ b : B, t < |∑ j : {j : Fin n // p j}, symGap h b (u j)|}

private lemma sumTail_eq_preimage_in {n : ℕ} (h : B → E → ℝ) (p : Fin n → Prop) [DecidablePred p]
    (t : ℝ) :
    sumTail h (univ.filter p) t =
      (Prod.fst ∘ MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => E × E) p) ⁻¹'
        sumTailSub h p t := by
  ext x
  simp only [sumTail, sumTailSub, Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply,
    MeasurableEquiv.piEquivPiSubtypeProd_apply]
  refine exists_congr fun b => ?_
  have hsum : ∑ j ∈ univ.filter p, symGap h b (x j) =
      ∑ j : {j : Fin n // p j}, symGap h b (x j.1) := by
    refine Finset.sum_bij (fun j hj => (⟨j, (Finset.mem_filter.mp hj).2⟩ : {j : Fin n // p j}))
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ hij; exact congrArg Subtype.val hij
    · intro j _; exact ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
    · intro _ _; rfl
  rw [hsum]

private lemma sumTail_compl_eq_preimage_out {n : ℕ} (h : B → E → ℝ)
    (p : Fin n → Prop) [DecidablePred p] (t : ℝ) :
    sumTail h (univ.filter p)ᶜ t =
      (Prod.snd ∘ MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => E × E) p) ⁻¹'
        sumTailSub h (fun j => ¬ p j) t := by
  ext x
  simp only [sumTail, sumTailSub, Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply,
    MeasurableEquiv.piEquivPiSubtypeProd_apply]
  refine exists_congr fun b => ?_
  have hsum : ∑ j ∈ (univ.filter p)ᶜ, symGap h b (x j) =
      ∑ j : {j : Fin n // ¬ p j}, symGap h b (x j.1) := by
    refine Finset.sum_bij
      (fun j hj => (⟨j, by simpa using Finset.mem_compl.mp hj⟩ : {j : Fin n // ¬ p j}))
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ hij; exact congrArg Subtype.val hij
    · intro j _
      exact ⟨j.1, Finset.mem_compl.mpr (by simpa using j.2), rfl⟩
    · intro _ _; rfl
  rw [hsum]

omit [MeasurableSpace E] in
private lemma sumTail_sub_flip_union {n : ℕ} (h : B → E → ℝ) (S : Finset (Fin n)) (t : ℝ) :
    sumTail h S t ⊆ sumTail h univ t ∪ flipCompl S ⁻¹' sumTail h univ t := by
  intro x ⟨b, hb⟩
  have hadd : (∑ j : Fin n, symGap h b (x j)) + (∑ j : Fin n, symGap h b (flipCompl S x j)) =
      2 * ∑ j ∈ S, symGap h b (x j) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not univ (· ∈ S)]
    have h1 : ∑ j ∈ univ.filter (· ∈ S), (symGap h b (x j) + symGap h b (flipCompl S x j)) =
        2 * ∑ j ∈ S, symGap h b (x j) := by
      have hfilt : univ.filter (· ∈ S) = S := by ext j; simp
      rw [hfilt, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => by simp [flipCompl, hj, two_mul]
    have h2 : ∑ j ∈ univ.filter (· ∉ S), (symGap h b (x j) + symGap h b (flipCompl S x j)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hnot : j ∉ S := (Finset.mem_filter.mp hj).2
      simp [flipCompl, hnot, symGap_swap]
    rw [h1, h2, add_zero]
  have htri : 2 * |∑ j ∈ S, symGap h b (x j)| ≤
      |∑ j : Fin n, symGap h b (x j)| + |∑ j : Fin n, symGap h b (flipCompl S x j)| := by
    calc 2 * |∑ j ∈ S, symGap h b (x j)|
        = |2 * ∑ j ∈ S, symGap h b (x j)| := by rw [abs_mul, abs_two]
      _ = |(∑ j : Fin n, symGap h b (x j)) + (∑ j : Fin n, symGap h b (flipCompl S x j))| := by
          rw [hadd]
      _ ≤ _ := abs_add_le _ _
  by_contra hnot
  rw [Set.mem_union, not_or] at hnot
  rcases hnot with ⟨h1, h2⟩
  have hn1 : |∑ j : Fin n, symGap h b (x j)| ≤ t := le_of_not_gt fun hlt => h1 ⟨b, hlt⟩
  have hn2 : |∑ j : Fin n, symGap h b (flipCompl S x j)| ≤ t := le_of_not_gt fun hlt => h2 ⟨b, hlt⟩
  linarith

private lemma sumTail_compl_le [IsProbabilityMeasure Q] {n : ℕ} (h : B → E → ℝ)
    (S : Finset (Fin n)) (t : ℝ) :
    (prodLaw (Q.prod Q) n) (sumTail h Sᶜ t) ≤ 2 * (prodLaw (Q.prod Q) n) (sumTail h univ t) := by
  let μ := prodLaw (Q.prod Q) n
  let D := toMeasurable μ (sumTail h univ t)
  have mD : MeasurableSet D := measurableSet_toMeasurable _ _
  have hsub : sumTail h Sᶜ t ⊆ D ∪ flipCompl S ⁻¹' D := by
    intro x ⟨b, hb⟩
    have hsub_eq : (∑ j : Fin n, symGap h b (x j)) - (∑ j : Fin n, symGap h b (flipCompl S x j)) =
        2 * ∑ j ∈ Sᶜ, symGap h b (x j) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_filter_add_sum_filter_not univ (· ∈ S)]
      have h1 : ∑ j ∈ univ.filter (· ∈ S), (symGap h b (x j) - symGap h b (flipCompl S x j)) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        simp [flipCompl, (Finset.mem_filter.mp hj).2]
      have h2 : ∑ j ∈ univ.filter (· ∉ S), (symGap h b (x j) - symGap h b (flipCompl S x j)) =
          2 * ∑ j ∈ Sᶜ, symGap h b (x j) := by
        have hfilt : univ.filter (· ∉ S) = Sᶜ := by ext j; simp
        rw [hfilt, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hnot : j ∉ S := Finset.mem_compl.mp hj
        simp [flipCompl, hnot, symGap_swap, two_mul]
      rw [h1, zero_add, h2]
    have htri : 2 * |∑ j ∈ Sᶜ, symGap h b (x j)| ≤
        |∑ j : Fin n, symGap h b (x j)| + |∑ j : Fin n, symGap h b (flipCompl S x j)| := by
      calc 2 * |∑ j ∈ Sᶜ, symGap h b (x j)|
          = |2 * ∑ j ∈ Sᶜ, symGap h b (x j)| := by rw [abs_mul, abs_two]
        _ = |(∑ j : Fin n, symGap h b (x j)) - (∑ j : Fin n, symGap h b (flipCompl S x j))| := by
            rw [hsub_eq]
        _ ≤ _ := abs_sub _ _
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨h1, h2⟩
    have hn1 : |∑ j : Fin n, symGap h b (x j)| ≤ t :=
      le_of_not_gt fun hlt => h1 (subset_toMeasurable _ _ ⟨b, hlt⟩)
    have hn2 : |∑ j : Fin n, symGap h b (flipCompl S x j)| ≤ t :=
      le_of_not_gt fun hlt => h2 (subset_toMeasurable _ _ ⟨b, hlt⟩)
    linarith
  calc μ (sumTail h Sᶜ t)
      ≤ μ (D ∪ flipCompl S ⁻¹' D) := measure_mono hsub
    _ ≤ μ D + μ (flipCompl S ⁻¹' D) := measure_union_le _ _
    _ = μ D + μ D := by rw [(measurePreserving_flipCompl S).measure_preimage mD.nullMeasurableSet]
    _ = 2 * μ D := (two_mul _).symm
    _ = 2 * μ (sumTail h univ t) := by rw [measure_toMeasurable]

/-- Outer-probability Hoffmann–Jørgensen tail inequality (vdV–W Propositions A.1.2 & A.1.5)
for unscaled symmetrized partial sums on `(Q × Q)^n`, with no `Pointwise` assumption. -/
private lemma hj_tail_outer [IsProbabilityMeasure Q] {n : ℕ} [NeZero n]
    {h : B → E → ℝ} {G : E → ℝ} (hb : ∀ b z, |h b z| ≤ G z)
    {t : ℝ} (ht : 0 ≤ t) :
    let μ := prodLaw (Q.prod Q) n
    μ (sumTail h univ (3 * t)) ≤
      μ {x | t < maxEnv (symEnv G) x} + 4 * (μ (sumTail h univ t)) ^ 2 := by
  intro μ
  let ν := Q.prod Q
  let p (m : Fin n) (j : Fin n) : Prop := j.val < m.val + 1
  let S (m : Fin n) : Finset (Fin n) := univ.filter (p m)
  let e (m : Fin n) := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => E × E) (p m)
  have he (m : Fin n) : MeasurePreserving (e m) μ
      ((Measure.pi fun _ : {j : Fin n // p m j} => ν).prod
       (Measure.pi fun _ : {j : Fin n // ¬ p m j} => ν)) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => ν) (p m)
  -- Minimal measurable covers on the prefix factor `{j // p m j}`
  let C (m : Fin n) : Set ({j : Fin n // p m j} → E × E) :=
    toMeasurable (Measure.pi fun _ : {j : Fin n // p m j} => ν) (sumTailSub h (p m) t)
  have mC (m : Fin n) : MeasurableSet (C m) := measurableSet_toMeasurable _ _
  -- Restriction from `p m` to `p l` for `l < m`
  let res {l m : Fin n} (hlm : l < m) :
      ({j : Fin n // p m j} → E × E) → ({j : Fin n // p l j} → E × E) :=
    fun u j => u ⟨j.1, lt_trans j.2 (by omega)⟩
  have mres {l m : Fin n} (hlm : l < m) : Measurable (res hlm) :=
    Measurable.of_eval fun j => measurable_pi_apply _
  -- Disjoint first-hit measurable sets on the prefix factor `{j // p m j}`
  let Hred (m : Fin n) : Set ({j : Fin n // p m j} → E × E) :=
    C m \ ⋃ (l : Fin n) (hlm : l < m), res hlm ⁻¹' C l
  have mHred (m : Fin n) : MeasurableSet (Hred m) :=
    (mC m).diff (MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun hlm => (mC l).preimage (mres hlm))
  let Bfull (m : Fin n) : Set (Fin n → E × E) := (Prod.fst ∘ e m) ⁻¹' C m
  let H (m : Fin n) : Set (Fin n → E × E) := (Prod.fst ∘ e m) ⁻¹' Hred m
  have mH (m : Fin n) : MeasurableSet (H m) :=
    (mHred m).preimage (measurable_fst.comp (e m).measurable)
  have hH_eq (m : Fin n) : H m = Bfull m \ ⋃ (l : Fin n) (_ : l < m), Bfull l := by
    ext x
    simp [H, Hred, Bfull, res, e]
  have hH_disj : Pairwise (Function.onFun Disjoint H) := by
    have aux {i j : Fin n} (hij : i < j) : Disjoint (H i) (H j) := by
      rw [Set.disjoint_left]
      intro x hxi hxj
      rw [hH_eq] at hxi hxj
      exact hxj.2 (Set.mem_iUnion₂.mpr ⟨i, hij, hxi.1⟩)
    intro i j hij
    exact (lt_or_gt_of_ne hij).elim aux fun hji => (aux hji).symm
  -- Measurable cover `D` of the full tail `sumTail h univ t`
  let D := toMeasurable μ (sumTail h univ t)
  have mD : MeasurableSet D := measurableSet_toMeasurable _ _
  -- Step 1: Outer-probability Lévy maximal inequality (vdV–W Prop A.1.2)
  have hLevy : ∑ m : Fin n, μ (H m) ≤ 2 * μ (sumTail h univ t) := by
    have hstep (m : Fin n) : μ (H m) ≤ 2 * μ (H m ∩ D) := by
      let U := D ∪ flipCompl (S m) ⁻¹' D
      have mU : MeasurableSet U :=
        mD.union (mD.preimage (measurePreserving_flipCompl (Q := Q) (S m)).measurable)
      have hB_eq : μ (Bfull m) = μ (sumTail h (S m) t) := by
        rw [sumTail_eq_preimage_in h (p m) t,
          outer_measure_preimage_of_equiv_fst (e m) (he m) (C m),
          outer_measure_preimage_of_equiv_fst (e m) (he m) (sumTailSub h (p m) t)]
        exact measure_toMeasurable _
      have hsub_BU : sumTail h (S m) t ⊆ Bfull m ∩ U := by
        intro x hx
        refine ⟨?_, ?_⟩
        · rw [sumTail_eq_preimage_in h (p m) t] at hx
          exact subset_toMeasurable _ _ hx
        · rcases sumTail_sub_flip_union h (S m) t hx with h1 | h2
          · exact Or.inl (subset_toMeasurable _ _ h1)
          · exact Or.inr (subset_toMeasurable _ _ h2)
      have hBU_eq : μ (Bfull m ∩ U) = μ (Bfull m) := by
        apply le_antisymm (measure_mono Set.inter_subset_left)
        rw [hB_eq]
        exact measure_mono hsub_BU
      have hdiff_zero : μ (Bfull m \ U) = 0 := by
        have hadd := measure_inter_add_sdiff (μ := μ) (Bfull m) mU
        rw [hBU_eq] at hadd
        have hfin : μ (Bfull m) ≠ ⊤ := measure_ne_top μ _
        exact (ENNReal.add_left_inj hfin).mp (by simpa using hadd)
      have hH_sub_B : H m ⊆ Bfull m := by rw [hH_eq]; exact Set.sdiff_subset
      have hHdiff : μ (H m \ U) = 0 :=
        le_antisymm ((measure_mono (Set.sdiff_subset_sdiff_left hH_sub_B)).trans hdiff_zero.le)
          zero_le
      have hH_flip : flipCompl (S m) ⁻¹' H m = H m := by
        ext x
        have hfst : (e m (flipCompl (S m) x)).1 = (e m x).1 := by
          funext j
          have hjS : j.1 ∈ S m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
          simp [e, flipCompl, hjS]
        simp only [Set.mem_preimage, H, Function.comp_apply, hfst]
      calc μ (H m)
          = μ (H m ∩ U) + μ (H m \ U) := (measure_inter_add_sdiff _ mU).symm
        _ = μ (H m ∩ U) := by rw [hHdiff, add_zero]
        _ = μ ((H m ∩ D) ∪ (H m ∩ flipCompl (S m) ⁻¹' D)) := by rw [Set.inter_union_distrib_left]
        _ ≤ μ (H m ∩ D) + μ (H m ∩ flipCompl (S m) ⁻¹' D) := measure_union_le _ _
        _ = μ (H m ∩ D) + μ (flipCompl (S m) ⁻¹' (H m ∩ D)) := by
            rw [Set.preimage_inter, hH_flip]
        _ = μ (H m ∩ D) + μ (H m ∩ D) := by
            rw [(measurePreserving_flipCompl (S m)).measure_preimage ((mH m).inter mD).nullMeasurableSet]
        _ = 2 * μ (H m ∩ D) := (two_mul _).symm
    have hHD_disj : Pairwise (Function.onFun Disjoint fun m => H m ∩ D) :=
      fun i j hij => (hH_disj hij).mono Set.inter_subset_left Set.inter_subset_left
    calc ∑ m : Fin n, μ (H m)
        ≤ ∑ m : Fin n, 2 * μ (H m ∩ D) := Finset.sum_le_sum fun m _ => hstep m
      _ = 2 * ∑ m : Fin n, μ (H m ∩ D) := (Finset.mul_sum _ _ _).symm
      _ = 2 * μ (⋃ m : Fin n, H m ∩ D) := by
          rw [measure_iUnion hHD_disj fun m => (mH m).inter mD, tsum_fintype]
      _ ≤ 2 * μ D :=
          mul_le_mul' le_rfl (measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_right))
      _ = 2 * μ (sumTail h univ t) := by rw [measure_toMeasurable]
  -- Step 2: Independent tail covers `T m` on `{j // ¬ p m j}`
  let Tred (m : Fin n) : Set ({j : Fin n // ¬ p m j} → E × E) :=
    toMeasurable (Measure.pi fun _ : {j : Fin n // ¬ p m j} => ν) (sumTailSub h (fun j => ¬ p m j) t)
  let T (m : Fin n) : Set (Fin n → E × E) := (Prod.snd ∘ e m) ⁻¹' Tred m
  have hT_le (m : Fin n) : μ (T m) ≤ 2 * μ (sumTail h univ t) := by
    have hTeq : μ (T m) = μ (sumTail h (S m)ᶜ t) := by
      rw [sumTail_compl_eq_preimage_out h (p m) t,
        outer_measure_preimage_of_equiv_snd (e m) (he m) (Tred m),
        outer_measure_preimage_of_equiv_snd (e m) (he m) (sumTailSub h (fun j => ¬ p m j) t)]
      exact measure_toMeasurable _
    rw [hTeq]
    exact sumTail_compl_le h (S m) t
  have hHT_mul (m : Fin n) : μ (H m ∩ T m) = μ (H m) * μ (T m) := by
    have hpre : H m ∩ T m = e m ⁻¹' (Hred m ×ˢ Tred m) := by
      ext x; simp [H, T, Set.mem_prod]
    rw [hpre, (he m).measure_preimage_emb (e m).measurableEmbedding, Measure.prod_prod]
    rw [← outer_measure_preimage_of_equiv_fst (e m) (he m) (Hred m),
        ← outer_measure_preimage_of_equiv_snd (e m) (he m) (Tred m)]
  -- Step 3: Pointwise inclusion for `sumTail h univ (3 * t)`
  have hinc : sumTail h univ (3 * t) ⊆
      {x | t < maxEnv (symEnv G) x} ∪ ⋃ m : Fin n, (H m ∩ T m) := by
    intro x ⟨b, hb3⟩
    by_cases hmax : t < maxEnv (symEnv G) x
    · exact Or.inl hmax
    right
    have hmax_le : maxEnv (symEnv G) x ≤ t := le_of_not_gt hmax
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    let mLast : Fin n := ⟨n - 1, by omega⟩
    have hSlast : S mLast = univ := by
      ext j
      simp only [S, p, Finset.mem_filter, Finset.mem_univ, true_and, mLast]
      exact iff_true_intro (by have := j.isLt; omega)
    have hxLast : x ∈ Bfull mLast := by
      have hx : x ∈ sumTail h (S mLast) t := by
        rw [hSlast]
        exact ⟨b, by linarith⟩
      rw [sumTail_eq_preimage_in h (p mLast) t] at hx
      exact subset_toMeasurable _ _ hx
    let hits : Finset (Fin n) := univ.filter fun l : Fin n => x ∈ Bfull l
    have hne : hits.Nonempty :=
      ⟨mLast, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxLast⟩⟩
    let m : Fin n := hits.min' hne
    have hm_mem : x ∈ Bfull m := (Finset.mem_filter.mp (Finset.min'_mem hits hne)).2
    have hm_min : ∀ l : Fin n, l < m → x ∉ Bfull l := by
      intro l hlm hxl
      have hle := Finset.min'_le hits l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxl⟩)
      exact hlm.not_ge hle
    have hxH : x ∈ H m := by
      rw [hH_eq]
      exact ⟨hm_mem, fun hxU => by
        obtain ⟨l, hlm, hxl⟩ := Set.mem_iUnion₂.mp hxU
        exact hm_min l hlm hxl⟩
    -- Bound the strictly-before-`m` sum by `t`
    have hbefore_le : |∑ j ∈ prefixSet n m.val, symGap h b (x j)| ≤ t := by
      rcases Nat.eq_zero_or_pos m.val with h0 | hpos
      · have hemp : prefixSet n m.val = ∅ := by
          ext j; simp [prefixSet, h0]
        rw [hemp, Finset.sum_empty, abs_zero]
        exact ht
      · let l : Fin n := ⟨m.val - 1, by omega⟩
        have hlm : l < m := by change m.val - 1 < m.val; omega
        have hSl : S l = prefixSet n m.val := by
          ext j
          simp only [S, p, prefixSet, Finset.mem_filter, Finset.mem_univ, true_and, l]
          omega
        by_contra! hgt
        have hxSl : x ∈ sumTail h (S l) t := ⟨b, by rwa [hSl]⟩
        rw [sumTail_eq_preimage_in h (p l) t] at hxSl
        exact hm_min l hlm (subset_toMeasurable _ _ hxSl)
    -- Split `∑ j : Fin n` into `prefixSet n m.val`, `{m}`, and `(S m)ᶜ`
    have hsplit_sum : ∑ j : Fin n, symGap h b (x j) =
        (∑ j ∈ prefixSet n m.val, symGap h b (x j)) + symGap h b (x m) +
        (∑ j ∈ (S m)ᶜ, symGap h b (x j)) := by
      rw [← Finset.sum_add_sum_compl (S m)]
      congr 1
      have hSm_eq : S m = insert m (prefixSet n m.val) := by
        ext j
        simp only [S, p, prefixSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]
        omega
      have hm_notin : m ∉ prefixSet n m.val := by
        simp [prefixSet]
      rw [hSm_eq, Finset.sum_insert hm_notin, add_comm]
    have hm_single : |symGap h b (x m)| ≤ t :=
      (symGap_abs_le hb b (x m)).trans ((le_maxEnv (symEnv G) x m).trans hmax_le)
    have htail_gt : t < |∑ j ∈ (S m)ᶜ, symGap h b (x j)| := by
      have htri : |∑ j : Fin n, symGap h b (x j)| ≤
          |∑ j ∈ prefixSet n m.val, symGap h b (x j)| + |symGap h b (x m)| +
          |∑ j ∈ (S m)ᶜ, symGap h b (x j)| := by
        rw [hsplit_sum]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      linarith
    have hxT : x ∈ T m := by
      have hx : x ∈ sumTail h (S m)ᶜ t := ⟨b, htail_gt⟩
      rw [sumTail_compl_eq_preimage_out h (p m) t] at hx
      exact subset_toMeasurable _ _ hx
    exact Set.mem_iUnion.mpr ⟨m, hxH, hxT⟩
  -- Step 4: Combine via union bound, independence, and Lévy
  calc μ (sumTail h univ (3 * t))
      ≤ μ ({x | t < maxEnv (symEnv G) x} ∪ ⋃ m : Fin n, (H m ∩ T m)) := measure_mono hinc
    _ ≤ μ {x | t < maxEnv (symEnv G) x} + μ (⋃ m : Fin n, (H m ∩ T m)) := measure_union_le _ _
    _ ≤ μ {x | t < maxEnv (symEnv G) x} + ∑ m : Fin n, μ (H m ∩ T m) :=
        add_le_add le_rfl ((measure_iUnion_le _).trans (by rw [tsum_fintype]))
    _ = μ {x | t < maxEnv (symEnv G) x} + ∑ m : Fin n, μ (H m) * μ (T m) := by
        simp_rw [hHT_mul]
    _ ≤ μ {x | t < maxEnv (symEnv G) x} +
          ∑ m : Fin n, μ (H m) * (2 * μ (sumTail h univ t)) :=
        add_le_add le_rfl (Finset.sum_le_sum fun m _ => mul_le_mul' le_rfl (hT_le m))
    _ = μ {x | t < maxEnv (symEnv G) x} +
          (∑ m : Fin n, μ (H m)) * (2 * μ (sumTail h univ t)) := by
        rw [← Finset.sum_mul]
    _ ≤ μ {x | t < maxEnv (symEnv G) x} +
          (2 * μ (sumTail h univ t)) * (2 * μ (sumTail h univ t)) :=
        add_le_add le_rfl (mul_le_mul' hLevy le_rfl)
    _ = μ {x | t < maxEnv (symEnv G) x} + 4 * (μ (sumTail h univ t)) ^ 2 := by
        congr 1; ring

/-- Change of variables `∫⁻ u in Ioi (3 * t₀), g u = 3 * ∫⁻ t in Ioi t₀, g (3 * t)` for `volume`. -/
private lemma setLIntegral_Ioi_three_mul (g : ℝ → ℝ≥0∞) (hg : Measurable g) (t₀ : ℝ) :
    ∫⁻ u in Set.Ioi (3 * t₀), g u ∂volume = 3 * ∫⁻ t in Set.Ioi t₀, g (3 * t) ∂volume := by
  have hmap : Measure.map (fun t : ℝ => (3 : ℝ) * t) volume = (ENNReal.ofReal |(3 : ℝ)⁻¹|) • volume :=
    Real.map_volume_mul_left (by norm_num : (3 : ℝ) ≠ 0)
  have hpre : (fun t : ℝ => (3 : ℝ) * t) ⁻¹' Set.Ioi (3 * t₀) = Set.Ioi t₀ := by
    ext t; simp only [Set.mem_preimage, Set.mem_Ioi]; constructor <;> intro h <;> linarith
  have h1 : ∫⁻ u in Set.Ioi (3 * t₀), g u ∂(Measure.map (fun t : ℝ => (3 : ℝ) * t) volume) =
      ∫⁻ t in Set.Ioi t₀, g (3 * t) ∂volume := by
    rw [setLIntegral_map measurableSet_Ioi hg (measurable_const_mul 3), hpre]
  rw [hmap, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul] at h1
  have h3inv : ENNReal.ofReal |(3 : ℝ)⁻¹| = (3 : ℝ≥0∞)⁻¹ := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < (3 : ℝ)⁻¹), ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [h3inv] at h1
  calc ∫⁻ u in Set.Ioi (3 * t₀), g u ∂volume
      = 3 * ((3 : ℝ≥0∞)⁻¹ * ∫⁻ u in Set.Ioi (3 * t₀), g u ∂volume) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    _ = 3 * ∫⁻ t in Set.Ioi t₀, g (3 * t) ∂volume := by rw [h1]

/-- Layer-cake Hoffmann–Jørgensen `p = 1` bound for outer expectations (vdV–W Lemma 2.3.11). -/
private lemma hj_lintegral_bound [IsProbabilityMeasure Q] {n : ℕ} [NeZero n]
    {h : B → E → ℝ} {G : E → ℝ} (hb : ∀ b z, |h b z| ≤ G z)
    (mG : Measurable G) (hG0 : ∀ z, 0 ≤ G z) (hG2 : MemLp G 2 Q)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hrare : (prodLaw (Q.prod Q) n) (sumTail h univ t₀) ≤ (24 : ℝ≥0∞)⁻¹) :
    let μ := prodLaw (Q.prod Q) n
    ∫⁻ u in Set.Ioi (0 : ℝ), μ (sumTail h univ u) ∂volume ≤
      ENNReal.ofReal (6 * t₀) + 6 * ∫⁻ x, ENNReal.ofReal (maxEnv (symEnv G) x) ∂μ := by
  intro μ
  let tailProb : ℝ → ℝ≥0∞ := fun u => μ (sumTail h univ u)
  have hanti : Antitone tailProb := fun u₁ u₂ hu =>
    measure_mono fun x ⟨b, hb'⟩ => ⟨b, hu.trans_lt hb'⟩
  have mTail : Measurable tailProb := hanti.measurable
  let I : ℝ≥0∞ := ∫⁻ u in Set.Ioi (0 : ℝ), tailProb u ∂volume
  -- Show `I ≠ ⊤` by dominating with the integrable envelope sum
  let Bsum : (Fin n → E × E) → ℝ := fun x => ∑ j : Fin n, symEnv G (x j)
  have mBsum : Measurable Bsum :=
    Finset.measurable_fun_sum univ fun j _ => (symEnv_measurable mG).comp (measurable_pi_apply j)
  have hBsum_nn (x) : 0 ≤ Bsum x := Finset.sum_nonneg fun j _ => symEnv_nonneg hG0 (x j)
  have hBsum_int : Integrable Bsum μ := by
    refine integrable_finsetSum univ fun j _ => ?_
    exact (measurePreserving_eval (fun _ : Fin n => Q.prod Q) j).integrable_comp_of_integrable
      ((symEnv_memLp hG2).integrable one_le_two)
  have hI_ne_top : I ≠ ⊤ := by
    have hle : I ≤ ∫⁻ u in Set.Ioi (0 : ℝ), μ {x | u < Bsum x} ∂volume := by
      refine setLIntegral_mono' measurableSet_Ioi fun u _ => ?_
      refine measure_mono fun x ⟨b, hbt⟩ => ?_
      refine hbt.trans_le ((abs_sum_le_sum_abs _ _).trans ?_)
      exact Finset.sum_le_sum fun j _ => symGap_abs_le hb b (x j)
    have hlayer : ∫⁻ u in Set.Ioi (0 : ℝ), μ {x | u < Bsum x} ∂volume =
        ∫⁻ x, ENNReal.ofReal (Bsum x) ∂μ := by
      symm
      exact lintegral_eq_lintegral_meas_lt μ (ae_of_all _ hBsum_nn) mBsum.aemeasurable
    rw [hlayer] at hle
    have hfin : (∫⁻ x, ENNReal.ofReal (Bsum x) ∂μ) ≠ ⊤ :=
      ((hasFiniteIntegral_iff_ofReal (ae_of_all _ hBsum_nn)).mp hBsum_int.2).ne
    exact ne_top_of_le_ne_top hfin hle
  -- Split `Ioi 0` at `3 * t₀`
  have hsplit_set : Set.Ioi (0 : ℝ) ⊆ Set.Ioc 0 (3 * t₀) ∪ Set.Ioi (3 * t₀) := by
    intro u hu
    rcases le_or_gt u (3 * t₀) with hle | hgt
    · exact Or.inl ⟨hu, hle⟩
    · exact Or.inr hgt
  have hI_split : I ≤ (∫⁻ u in Set.Ioc 0 (3 * t₀), tailProb u ∂volume) +
      (∫⁻ u in Set.Ioi (3 * t₀), tailProb u ∂volume) :=
    (lintegral_mono_set hsplit_set).trans (lintegral_union_le _ _ _)
  have hfirst : ∫⁻ u in Set.Ioc 0 (3 * t₀), tailProb u ∂volume ≤ ENNReal.ofReal (3 * t₀) := by
    calc ∫⁻ u in Set.Ioc 0 (3 * t₀), tailProb u ∂volume
        ≤ ∫⁻ _ in Set.Ioc 0 (3 * t₀), (1 : ℝ≥0∞) ∂volume :=
          setLIntegral_mono' measurableSet_Ioc fun u _ => prob_le_one
      _ = volume (Set.Ioc 0 (3 * t₀)) := by simp
      _ = ENNReal.ofReal (3 * t₀) := by rw [Real.volume_Ioc, sub_zero]
  have hmax_layer : ∫⁻ t in Set.Ioi (0 : ℝ), μ {x | t < maxEnv (symEnv G) x} ∂volume =
      ∫⁻ x, ENNReal.ofReal (maxEnv (symEnv G) x) ∂μ := by
    symm
    exact lintegral_eq_lintegral_meas_lt μ
      (ae_of_all _ fun x => maxEnv_nonneg (symEnv_nonneg hG0) x)
      (measurable_maxEnv (symEnv_measurable mG)).aemeasurable
  have hsecond : ∫⁻ u in Set.Ioi (3 * t₀), tailProb u ∂volume ≤
      3 * (∫⁻ x, ENNReal.ofReal (maxEnv (symEnv G) x) ∂μ) + (2 : ℝ≥0∞)⁻¹ * I := by
    rw [setLIntegral_Ioi_three_mul tailProb mTail t₀]
    have hpt (t : ℝ) (ht : t ∈ Set.Ioi t₀) :
        tailProb (3 * t) ≤ μ {x | t < maxEnv (symEnv G) x} + (6 : ℝ≥0∞)⁻¹ * tailProb t := by
      have ht_nn : 0 ≤ t := ht₀.trans (le_of_lt ht)
      have hsq : 4 * tailProb t ^ 2 ≤ (6 : ℝ≥0∞)⁻¹ * tailProb t := by
        rw [sq, ← mul_assoc]
        have h1 : 4 * tailProb t ≤ 4 * (24 : ℝ≥0∞)⁻¹ :=
          mul_le_mul' le_rfl ((hanti (le_of_lt ht)).trans hrare)
        have h424 : (4 : ℝ≥0∞) * (24 : ℝ≥0∞)⁻¹ = (6 : ℝ≥0∞)⁻¹ := by
          rw [show (24 : ℝ≥0∞) = 4 * 6 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
            ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
        rw [h424] at h1
        exact mul_le_mul' h1 le_rfl
      exact (hj_tail_outer hb ht_nn).trans (add_le_add le_rfl hsq)
    have hmeas_max : Measurable (fun t : ℝ => μ {x | t < maxEnv (symEnv G) x}) :=
      Antitone.measurable fun u₁ u₂ hu => measure_mono fun x hx => hu.trans_lt hx
    calc 3 * ∫⁻ t in Set.Ioi t₀, tailProb (3 * t) ∂volume
        ≤ 3 * ∫⁻ t in Set.Ioi t₀,
            (μ {x | t < maxEnv (symEnv G) x} + (6 : ℝ≥0∞)⁻¹ * tailProb t) ∂volume :=
          mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioi hpt)
      _ = 3 * ((∫⁻ t in Set.Ioi t₀, μ {x | t < maxEnv (symEnv G) x} ∂volume) +
            (6 : ℝ≥0∞)⁻¹ * ∫⁻ t in Set.Ioi t₀, tailProb t ∂volume) := by
          rw [lintegral_add_left hmeas_max, lintegral_const_mul _ mTail]
      _ = 3 * (∫⁻ t in Set.Ioi t₀, μ {x | t < maxEnv (symEnv G) x} ∂volume) +
            (2 : ℝ≥0∞)⁻¹ * ∫⁻ t in Set.Ioi t₀, tailProb t ∂volume := by
          rw [mul_add, ← mul_assoc]
          have h36 : (3 : ℝ≥0∞) * (6 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
            rw [show (6 : ℝ≥0∞) = 3 * 2 by norm_num,
              ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
              ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
          rw [h36]
      _ ≤ 3 * (∫⁻ t in Set.Ioi (0 : ℝ), μ {x | t < maxEnv (symEnv G) x} ∂volume) +
            (2 : ℝ≥0∞)⁻¹ * I :=
          add_le_add (mul_le_mul' le_rfl (lintegral_mono_set (Set.Ioi_subset_Ioi ht₀)))
            (mul_le_mul' le_rfl (lintegral_mono_set (Set.Ioi_subset_Ioi ht₀)))
      _ = 3 * (∫⁻ x, ENNReal.ofReal (maxEnv (symEnv G) x) ∂μ) + (2 : ℝ≥0∞)⁻¹ * I := by
          rw [hmax_layer]
  -- Absorb `(2 : ℝ≥0∞)⁻¹ * I`
  let A := ENNReal.ofReal (3 * t₀) + 3 * ∫⁻ x, ENNReal.ofReal (maxEnv (symEnv G) x) ∂μ
  have hIA : I ≤ A + (2 : ℝ≥0∞)⁻¹ * I := by
    calc I ≤ ENNReal.ofReal (3 * t₀) +
            (3 * (∫⁻ x, ENNReal.ofReal (maxEnv (symEnv G) x) ∂μ) + (2 : ℝ≥0∞)⁻¹ * I) :=
          hI_split.trans (add_le_add hfirst hsecond)
      _ = A + (2 : ℝ≥0∞)⁻¹ * I := by rw [add_assoc]
  have h2I : I + I ≤ 2 * A + I := by
    calc I + I = 2 * I := (two_mul I).symm
      _ ≤ 2 * (A + (2 : ℝ≥0∞)⁻¹ * I) := mul_le_mul' le_rfl hIA
      _ = 2 * A + 2 * ((2 : ℝ≥0∞)⁻¹ * I) := mul_add _ _ _
      _ = 2 * A + I := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hres : I ≤ 2 * A := (ENNReal.add_le_add_iff_right hI_ne_top).mp h2I
  refine hres.trans_eq ?_
  simp only [A, mul_add, ← mul_assoc]
  have h6t : (2 : ℝ≥0∞) * ENNReal.ofReal (3 * t₀) = ENNReal.ofReal (6 * t₀) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    ring_nf
  have h23 : (2 : ℝ≥0∞) * 3 = 6 := by norm_num
  rw [h6t, h23]

/-- Existence of a pointwise measurable integrable majorant `V` on `(Q × Q)^n` for the
scaled symmetrized supremum, with integral controlled by `τ` and `maxEnv / √n` (vdV–W Lemma 2.3.11). -/
private lemma exists_symmetrized_majorant [IsProbabilityMeasure Q] {n : ℕ} [NeZero n]
    {h : B → E → ℝ} {G : E → ℝ} (hb : ∀ b z, |h b z| ≤ G z)
    (mG : Measurable G) (hG0 : ∀ z, 0 ≤ G z) (hG2 : MemLp G 2 Q)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hrare : (prodLaw (Q.prod Q) n) (sumTail h univ (τ * √n)) ≤ (24 : ℝ≥0∞)⁻¹) :
    let μ := prodLaw (Q.prod Q) n
    ∃ V : (Fin n → E × E) → ℝ,
      Measurable V ∧ (∀ x, 0 ≤ V x) ∧ Integrable V μ ∧
      (∀ x, ∀ b : B, |(∑ j : Fin n, symGap h b (x j)) / √n| ≤ V x) ∧
      (∫ x, V x ∂μ) ≤ 6 * τ + 6 * ∫ x, maxEnv (symEnv G) x / √n ∂μ := by
  intro μ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hr_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  -- Countable rational measurable covers capped by the integrable envelope sum
  let Bsum : (Fin n → E × E) → ℝ := fun x => ∑ j : Fin n, symEnv G (x j)
  have mBsum : Measurable Bsum :=
    Finset.measurable_fun_sum univ fun j _ => (symEnv_measurable mG).comp (measurable_pi_apply j)
  have hBsum_nn (x) : 0 ≤ Bsum x := Finset.sum_nonneg fun j _ => symEnv_nonneg hG0 (x j)
  have hBsum_int : Integrable Bsum μ := by
    refine integrable_finsetSum univ fun j _ => ?_
    exact (measurePreserving_eval (fun _ : Fin n => Q.prod Q) j).integrable_comp_of_integrable
      ((symEnv_memLp hG2).integrable one_le_two)
  let D (q : ℚ) : Set (Fin n → E × E) := toMeasurable μ (sumTail h univ (q : ℝ))
  let Ecov (q : ℚ) : Set (Fin n → E × E) :=
    {x | (q : ℝ) < Bsum x} ∩ ⋂ (r : ℚ) (_ : r ≤ q), D r
  have mEcov (q : ℚ) : MeasurableSet (Ecov q) :=
    (measurableSet_lt measurable_const mBsum).inter
      (MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ => measurableSet_toMeasurable _ _)
  have hsub_Ecov (q : ℚ) : sumTail h univ (q : ℝ) ⊆ Ecov q := by
    intro x ⟨b, hbq⟩
    refine ⟨hbq.trans_le ((abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => symGap_abs_le hb b (x j))), ?_⟩
    refine Set.mem_iInter₂.mpr fun r hrq => subset_toMeasurable _ _ ⟨b, ?_⟩
    exact lt_of_le_of_lt (Rat.cast_le.mpr hrq) hbq
  have hEcov_le_D (q : ℚ) : Ecov q ⊆ D q := fun x hx =>
    Set.mem_iInter₂.mp hx.2 q le_rfl
  have hEcov_meas (q : ℚ) : μ (Ecov q) = μ (sumTail h univ (q : ℝ)) := by
    apply le_antisymm
    · exact (measure_mono (hEcov_le_D q)).trans_eq (measure_toMeasurable _)
    · exact measure_mono (hsub_Ecov q)
  have hEcov_anti {q₁ q₂ : ℚ} (hq : q₁ ≤ q₂) : Ecov q₂ ⊆ Ecov q₁ := by
    intro x hx
    refine ⟨show (q₁ : ℝ) < Bsum x from lt_of_le_of_lt (Rat.cast_le.mpr hq) hx.1, ?_⟩
    exact Set.mem_iInter₂.mpr fun r hr => Set.mem_iInter₂.mp hx.2 r (hr.trans hq)
  -- Measurable cover function `V0 : (Fin n → E × E) → ℝ≥0∞`
  let V0 : (Fin n → E × E) → ℝ≥0∞ := fun x =>
    ⨆ (q : ℚ) (_ : (0 : ℚ) ≤ q), (Ecov q).indicator (fun _ => ENNReal.ofReal (q : ℝ)) x
  have mV0 : Measurable V0 :=
    Measurable.iSup fun q => Measurable.iSup fun _ => measurable_const.indicator (mEcov q)
  have hV0_le_Bsum (x : Fin n → E × E) : V0 x ≤ ENNReal.ofReal (Bsum x) := by
    refine iSup₂_le fun q _ => ?_
    by_cases hx : x ∈ Ecov q
    · rw [Set.indicator_of_mem hx]
      exact ENNReal.ofReal_le_ofReal hx.1.le
    · rw [Set.indicator_of_notMem hx]
      exact zero_le
  let Vunscaled : (Fin n → E × E) → ℝ := fun x => (V0 x).toReal
  have mVu : Measurable Vunscaled := mV0.ennreal_toReal
  have hVu_nn (x) : 0 ≤ Vunscaled x := ENNReal.toReal_nonneg
  have hVu_le_Bsum (x) : Vunscaled x ≤ Bsum x := by
    have hfin : ENNReal.ofReal (Bsum x) ≠ ⊤ := ENNReal.ofReal_ne_top
    exact (ENNReal.toReal_mono hfin (hV0_le_Bsum x)).trans_eq (ENNReal.toReal_ofReal (hBsum_nn x))
  have hVu_int : Integrable Vunscaled μ :=
    hBsum_int.mono' mVu.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hVu_nn x)]; exact hVu_le_Bsum x)
  have hVu_ofReal (x) : ENNReal.ofReal (Vunscaled x) = V0 x :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hV0_le_Bsum x))
  -- Pointwise majorization of all `b : B`
  have hVu_maj (x : Fin n → E × E) (b : B) : |∑ j : Fin n, symGap h b (x j)| ≤ Vunscaled x := by
    by_contra! hlt
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have hq0 : (0 : ℚ) ≤ q := Rat.cast_nonneg.mp ((hVu_nn x).trans hq1.le)
    have hx : x ∈ Ecov q := hsub_Ecov q ⟨b, hq2⟩
    have hle : ENNReal.ofReal (q : ℝ) ≤ V0 x := by
      refine le_iSup₂_of_le q hq0 ?_
      rw [Set.indicator_of_mem hx]
    have hfin : V0 x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hV0_le_Bsum x)
    have hqle : (q : ℝ) ≤ Vunscaled x :=
      (ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr hq0)).symm.trans_le
        (ENNReal.toReal_mono hfin hle)
    linarith
  -- Tail measure domination for `u > 0`
  have hVu_tail (u : ℝ) (hu : 0 < u) : μ {x | u < Vunscaled x} ≤ μ (sumTail h univ u) := by
    have hset : {x | u < Vunscaled x} = ⋃ (q : ℚ) (_ : u < (q : ℝ)), Ecov q := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hlt
        have hlt' : ENNReal.ofReal u < V0 x := by
          rw [← hVu_ofReal x]
          exact (ENNReal.ofReal_lt_ofReal_iff (hu.trans hlt)).mpr hlt
        obtain ⟨q, hq'⟩ := lt_iSup_iff.mp hlt'
        obtain ⟨_, hqlt⟩ := lt_iSup_iff.mp hq'
        by_cases hx : x ∈ Ecov q
        · rw [Set.indicator_of_mem hx] at hqlt
          exact ⟨q, (ENNReal.ofReal_lt_ofReal_iff (Rat.cast_pos.mpr (by
            by_contra! hle
            have h0 : ENNReal.ofReal (q : ℝ) = 0 := ENNReal.ofReal_eq_zero.mpr (Rat.cast_nonpos.mpr hle)
            simp [h0] at hqlt))).mp hqlt, hx⟩
        · rw [Set.indicator_of_notMem hx] at hqlt
          exact False.elim (not_lt_zero hqlt)
      · rintro ⟨q, hqu, hx⟩
        have hq0 : (0 : ℚ) ≤ q := Rat.cast_nonneg.mp (hu.trans hqu).le
        have hle : ENNReal.ofReal (q : ℝ) ≤ V0 x := by
          refine le_iSup₂_of_le q hq0 ?_
          rw [Set.indicator_of_mem hx]
        have hfin : V0 x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hV0_le_Bsum x)
        have hqle : (q : ℝ) ≤ Vunscaled x :=
          (ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr hq0)).symm.trans_le
            (ENNReal.toReal_mono hfin hle)
        exact hqu.trans_le hqle
    rw [hset]
    -- Choose a strictly decreasing rational sequence converging to `u`
    have hex (k : ℕ) : ∃ q : ℚ, u < (q : ℝ) ∧ (q : ℝ) < u + 1 / ((k : ℝ) + 1) :=
      exists_rat_btwn (lt_add_of_pos_right u (by positivity))
    choose qseq hq_gt hq_lt using hex
    have hmon_seq : ∃ r : ℕ → ℚ, Antitone r ∧ (∀ k, u < (r k : ℝ)) ∧
        ∀ q : ℚ, u < (q : ℝ) → ∃ k, r k ≤ q := by
      let r : ℕ → ℚ := Nat.rec (qseq 0) fun k prev => min prev (qseq (k + 1))
      refine ⟨r, ?_, ?_, ?_⟩
      · exact antitone_nat_of_succ_le fun k => min_le_left _ _
      · intro k
        induction k with
        | zero => exact hq_gt 0
        | succ k ih =>
          change u < ((min (r k) (qseq (k + 1)) : ℚ) : ℝ)
          rw [Rat.cast_min]
          exact lt_min ih (hq_gt (k + 1))
      · intro q hq
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hq)
        refine ⟨k, ?_⟩
        have hle1 : r k ≤ qseq k := by
          cases k with
          | zero => exact le_rfl
          | succ k => exact min_le_right _ _
        have hlt2 : (qseq k : ℝ) < (q : ℝ) := by linarith [hq_lt k]
        exact hle1.trans (Rat.cast_le.mp hlt2.le)
    obtain ⟨r, hr_anti, hr_gt, hr_cofinal⟩ := hmon_seq
    have hunion : (⋃ (q : ℚ) (_ : u < (q : ℝ)), Ecov q) = ⋃ k : ℕ, Ecov (r k) := by
      apply Set.Subset.antisymm
      · refine Set.iUnion₂_subset fun q hq => ?_
        obtain ⟨k, hk⟩ := hr_cofinal q hq
        exact (hEcov_anti hk).trans (Set.subset_iUnion (fun k => Ecov (r k)) k)
      · exact Set.iUnion_subset fun k =>
          Set.subset_iUnion_of_subset (r k) (Set.subset_iUnion_of_subset (hr_gt k) Set.Subset.rfl)
    rw [hunion]
    have hmono : Monotone fun k => Ecov (r k) := fun a b hab => hEcov_anti (hr_anti hab)
    rw [hmono.measure_iUnion]
    refine iSup_le fun k => ?_
    rw [hEcov_meas (r k)]
    exact measure_mono fun x ⟨b, hbr⟩ => ⟨b, (hr_gt k).trans hbr⟩
  -- Integral bound on `Vunscaled`
  have hmax_int : Integrable (maxEnv (symEnv G)) μ := by
    refine hBsum_int.mono' (measurable_maxEnv (symEnv_measurable mG)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have hnn : 0 ≤ maxEnv (symEnv G) x := maxEnv_nonneg (symEnv_nonneg hG0) x
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact ciSup_le fun j => Finset.single_le_sum (f := fun i => symEnv G (x i))
      (fun i _ => symEnv_nonneg hG0 (x i)) (Finset.mem_univ j)
  have hlint_Vu : ∫⁻ x, ENNReal.ofReal (Vunscaled x) ∂μ ≤
      ENNReal.ofReal (6 * (τ * √n)) + 6 * ∫⁻ x, ENNReal.ofReal (maxEnv (symEnv G) x) ∂μ := by
    rw [lintegral_eq_lintegral_meas_lt μ (ae_of_all _ hVu_nn) mVu.aemeasurable]
    have hstep : ∫⁻ u in Set.Ioi (0 : ℝ), μ {x | u < Vunscaled x} ∂volume ≤
        ∫⁻ u in Set.Ioi (0 : ℝ), μ (sumTail h univ u) ∂volume :=
      setLIntegral_mono' measurableSet_Ioi fun u hu => hVu_tail u hu
    exact hstep.trans (hj_lintegral_bound hb mG hG0 hG2 (mul_nonneg hτ hr_pos.le) hrare)
  have hVu_integral : ∫ x, Vunscaled x ∂μ ≤
      6 * (τ * √n) + 6 * ∫ x, maxEnv (symEnv G) x ∂μ := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hVu_int (ae_of_all _ hVu_nn)
    have h2 := ofReal_integral_eq_lintegral_ofReal hmax_int
      (ae_of_all _ fun x => maxEnv_nonneg (symEnv_nonneg hG0) x)
    have hnn_rhs : 0 ≤ 6 * (τ * √n) + 6 * ∫ x, maxEnv (symEnv G) x ∂μ :=
      add_nonneg (by positivity) (mul_nonneg (by norm_num)
        (integral_nonneg fun x => maxEnv_nonneg (symEnv_nonneg hG0) x))
    rw [← h1, ← h2, show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
        (mul_nonneg (by norm_num) (integral_nonneg fun x =>
          maxEnv_nonneg (symEnv_nonneg hG0) x))] at hlint_Vu
    exact (ENNReal.ofReal_le_ofReal_iff hnn_rhs).mp hlint_Vu
  -- Scale by `1 / √n`
  refine ⟨fun x => Vunscaled x / √n, mVu.div_const _, fun x => div_nonneg (hVu_nn x) hr_pos.le,
    hVu_int.div_const _, ?_, ?_⟩
  · intro x b
    rw [abs_div, abs_of_pos hr_pos]
    exact div_le_div_of_nonneg_right (hVu_maj x b) hr_pos.le
  · rw [integral_div, integral_div]
    calc (∫ x, Vunscaled x ∂μ) / √n
        ≤ (6 * (τ * √n) + 6 * ∫ x, maxEnv (symEnv G) x ∂μ) / √n :=
          div_le_div_of_nonneg_right hVu_integral hr_pos.le
      _ = 6 * τ + 6 * ((∫ x, maxEnv (symEnv G) x ∂μ) / √n) := by
          field_simp [hr_pos.ne']

/-! ## `L²` envelope maximum truncation -/

/-- For a nonnegative `L²` envelope `M`, `𝔼[max_{j < n} M(X_j) / √n] → 0`. -/
private lemma maxEnv_div_sqrt_eventually_lt {ν : Measure Z} [IsProbabilityMeasure ν]
    {M : Z → ℝ} (mM : Measurable M) (hM0 : ∀ z, 0 ≤ M z) (hM2 : MemLp M 2 ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∫ x, maxEnv M x / √n ∂(prodLaw ν n) < ε := by
  let tailSq (K : ℝ) (z : Z) : ℝ := if K < M z then M z ^ 2 else 0
  have htail_int (K : ℝ) : Integrable (tailSq K) ν := by
    have heq : tailSq K = {z | K < M z}.indicator (fun z => M z ^ 2) := by
      funext z; by_cases hz : K < M z <;> simp [tailSq, hz]
    rw [heq]
    exact hM2.integrable_sq.indicator (measurableSet_lt measurable_const mM)
  have hlim : Tendsto (fun k : ℕ => ∫ z, tailSq k z ∂ν) atTop (𝓝 0) := by
    rw [← integral_zero Z ℝ (μ := ν)]
    refine tendsto_integral_of_dominated_convergence (fun z => M z ^ 2)
      (fun k => (htail_int k).aestronglyMeasurable) hM2.integrable_sq
      (fun k => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
    · unfold tailSq; split_ifs <;> simp [sq_nonneg]
    · apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (M z)] with k hk
      simp [tailSq, not_lt.mpr hk]
  obtain ⟨K, hK_lt⟩ := (hlim.eventually_lt_const (show 0 < ε ^ 2 / 2 by positivity)).exists
  have hN_lim : Tendsto (fun n : ℕ => (K : ℝ) ^ 2 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,
    hN_lim.eventually_lt_const (show 0 < ε ^ 2 / 2 by positivity)] with n hn hKn
  let : NeZero n := ⟨hn.ne'⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have htail_coord (j : Fin n) : Integrable (fun x : Fin n → Z => tailSq K (x j)) (prodLaw ν n) :=
    (measurePreserving_eval (fun _ : Fin n => ν) j).integrable_comp_of_integrable (htail_int K)
  have hdom_int : Integrable (fun x : Fin n → Z =>
      ((K : ℝ) ^ 2 / n + (∑ j : Fin n, tailSq K (x j)) / n + ε ^ 2) / (2 * ε)) (prodLaw ν n) := by
    have hsum : Integrable (fun x : Fin n → Z => ∑ j : Fin n, tailSq K (x j)) (prodLaw ν n) :=
      integrable_finsetSum univ fun j _ => htail_coord j
    exact (((integrable_const _).add (hsum.div_const _)).add (integrable_const _)).div_const _
  have hpt (x : Fin n → Z) : maxEnv M x / √n ≤
      ((K : ℝ) ^ 2 / n + (∑ j : Fin n, tailSq K (x j)) / n + ε ^ 2) / (2 * ε) := by
    have hsq : (maxEnv M x / √n) ^ 2 ≤ (K : ℝ) ^ 2 / n + (∑ j : Fin n, tailSq K (x j)) / n := by
      rw [div_pow, Real.sq_sqrt hn_pos.le, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j : Fin n => M (x j))
      change (⨆ i : Fin n, M (x i)) ^ 2 ≤ _
      rw [← hj]
      have hj_le : M (x j) ^ 2 ≤ (K : ℝ) ^ 2 + tailSq K (x j) := by
        unfold tailSq
        split_ifs with hlt
        · exact le_add_of_nonneg_left (sq_nonneg _)
        · rw [add_zero]
          exact pow_le_pow_left₀ (hM0 _) (le_of_not_gt hlt) 2
      have hsingle : tailSq K (x j) ≤ ∑ i : Fin n, tailSq K (x i) :=
        Finset.single_le_sum (f := fun i : Fin n => tailSq K (x i))
          (fun i _ => by unfold tailSq; split_ifs <;> positivity) (Finset.mem_univ j)
      linarith
    rw [le_div_iff₀ (by positivity : 0 < 2 * ε)]
    nlinarith [sq_nonneg (maxEnv M x / √n - ε)]
  have hint_lhs : Integrable (fun x : Fin n → Z => maxEnv M x / √n) (prodLaw ν n) :=
    hdom_int.mono' ((measurable_maxEnv mM).div_const _).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (maxEnv_nonneg hM0 x) hr_pos.le)]
        exact hpt x)
  have hsum_eq : (∫ x, (∑ j : Fin n, tailSq K (x j)) / n ∂(prodLaw ν n)) = ∫ z, tailSq K z ∂ν := by
    rw [integral_div, integral_finsetSum univ fun j _ => htail_coord j]
    have heach (j : Fin n) : ∫ x, tailSq K (x j) ∂(prodLaw ν n) = ∫ z, tailSq K z ∂ν :=
      mp_integral_comp (measurePreserving_eval (fun _ : Fin n => ν) j)
        (htail_int K).aestronglyMeasurable
    simp_rw [heach]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hn_pos.ne']
  calc ∫ x, maxEnv M x / √n ∂(prodLaw ν n)
      ≤ ∫ x, ((K : ℝ) ^ 2 / n + (∑ j : Fin n, tailSq K (x j)) / n + ε ^ 2) / (2 * ε)
          ∂(prodLaw ν n) :=
        integral_mono hint_lhs hdom_int hpt
    _ = ((K : ℝ) ^ 2 / n + (∫ z, tailSq K z ∂ν) + ε ^ 2) / (2 * ε) := by
        have hsum : Integrable (fun x : Fin n → Z => (∑ j : Fin n, tailSq K (x j)) / n)
            (prodLaw ν n) :=
          (integrable_finsetSum univ fun j _ => htail_coord j).div_const _
        have hsum1 : Integrable (fun x : Fin n → Z => (K : ℝ) ^ 2 / n + (∑ j : Fin n, tailSq K (x j)) / n)
            (prodLaw ν n) :=
          (integrable_const _).add hsum
        rw [integral_div, integral_add hsum1 (integrable_const _),
          integral_add (integrable_const _) hsum, integral_const, integral_const, probReal_univ,
          one_smul, one_smul, hsum_eq]
    _ < (ε ^ 2 / 2 + ε ^ 2 / 2 + ε ^ 2) / (2 * ε) := by
        exact div_lt_div_of_pos_right (by linarith) (by positivity)
    _ = ε := by field_simp [hε.ne']; ring

/-! ## Desymmetrization of a pointwise majorant -/

private def signVal (c : Bool) : ℝ := if c then 1 else -1

/-- Combine `(u, v)` into `Fin m → E × E`, swapping coordinate `j` when `ε j = false`. -/
private def swapSign {m : ℕ} (ε : Fin m → Bool) (p : (Fin m → E) × (Fin m → E))
    (j : Fin m) : E × E :=
  if ε j then (p.1 j, p.2 j) else (p.2 j, p.1 j)

private lemma measurePreserving_swapSign [IsProbabilityMeasure Q] {m : ℕ} (ε : Fin m → Bool) :
    MeasurePreserving (swapSign ε) ((prodLaw Q m).prod (prodLaw Q m)) (prodLaw (Q.prod Q) m) := by
  let e1 := (MeasurableEquiv.arrowProdEquivProdArrow E E (Fin m)).symm
  have he1 : MeasurePreserving e1 ((prodLaw Q m).prod (prodLaw Q m)) (prodLaw (Q.prod Q) m) :=
    (measurePreserving_arrowProdEquivProdArrow E E (Fin m) (fun _ => Q) (fun _ => Q)).symm
  let S : Finset (Fin m) := univ.filter fun j => ε j = true
  have he1_apply (u v : Fin m → E) (j : Fin m) : e1 (u, v) j = (u j, v j) := rfl
  have hcomp : swapSign ε = flipCompl S ∘ e1 := by
    funext ⟨u, v⟩ j
    by_cases hj : ε j = true
    · simp [swapSign, flipCompl, S, hj, he1_apply]
    · simp [swapSign, flipCompl, S, hj, he1_apply]
  rw [hcomp]
  exact (measurePreserving_flipCompl S).comp he1

private lemma desymmetrize_majorant [IsProbabilityMeasure Q] {m : ℕ} [NeZero m]
    {h : B → E → ℝ} (hInt : ∀ b, Integrable (h b) Q)
    (hZero : ∀ b, ∫ z, h b z ∂Q = 0)
    {V : (Fin m → E × E) → ℝ} (mV : Measurable V) (hV0 : ∀ z, 0 ≤ V z)
    (hVint : Integrable V (prodLaw (Q.prod Q) m))
    (hVmaj : ∀ z, ∀ b : B, |(∑ j : Fin m, symGap h b (z j)) / √m| ≤ V z)
    (ε : Fin m → Bool) :
    let M : (Fin m → E) → ℝ := fun u => ∫ v, V (swapSign ε (u, v)) ∂(prodLaw Q m)
    Measurable M ∧ (∀ u, 0 ≤ M u) ∧ Integrable M (prodLaw Q m) ∧
      (∫ u, M u ∂(prodLaw Q m) = ∫ z, V z ∂(prodLaw (Q.prod Q) m)) ∧
      (∀ᵐ u ∂(prodLaw Q m), ∀ b : B,
        |(∑ j : Fin m, signVal (ε j) * h b (u j)) / √m| ≤ M u) := by
  intro M
  have mp := measurePreserving_swapSign (Q := Q) ε
  have hcomp_meas : Measurable (fun p : (Fin m → E) × (Fin m → E) => V (swapSign ε p)) :=
    mV.comp mp.measurable
  have hcomp_int : Integrable (fun p : (Fin m → E) × (Fin m → E) => V (swapSign ε p))
      ((prodLaw Q m).prod (prodLaw Q m)) :=
    mp.integrable_comp_of_integrable hVint
  have mM : Measurable M := hcomp_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hM0 (u) : 0 ≤ M u := integral_nonneg fun v => hV0 _
  have hMint : Integrable M (prodLaw Q m) := hcomp_int.integral_prod_left
  have hMeq : ∫ u, M u ∂(prodLaw Q m) = ∫ z, V z ∂(prodLaw (Q.prod Q) m) := by
    rw [← integral_prod _ hcomp_int]
    exact mp_integral_comp mp hVint.aestronglyMeasurable
  have hMae : ∀ᵐ u ∂(prodLaw Q m), ∀ b : B,
      |(∑ j : Fin m, signVal (ε j) * h b (u j)) / √m| ≤ M u := by
    have hae_int : ∀ᵐ u ∂(prodLaw Q m),
        Integrable (fun v => V (swapSign ε (u, v))) (prodLaw Q m) :=
      (integrable_prod_iff hcomp_int.aestronglyMeasurable).mp hcomp_int |>.1
    filter_upwards [hae_int] with u hu_int b
    have hcoord_int (j : Fin m) : Integrable (fun v : Fin m → E => h b (v j)) (prodLaw Q m) :=
      (measurePreserving_eval (fun _ : Fin m => Q) j).integrable_comp_of_integrable (hInt b)
    let φ : (Fin m → E) → ℝ := fun v =>
      (∑ j : Fin m, signVal (ε j) * (h b (u j) - h b (v j))) / √m
    have hφ_eq (v : Fin m → E) : φ v = (∑ j : Fin m, symGap h b (swapSign ε (u, v) j)) / √m := by
      dsimp only [φ]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      cases hεj : ε j <;> simp [swapSign, symGap, signVal, hεj]
    have hterm_int (j : Fin m) :
        Integrable (fun v : Fin m → E => signVal (ε j) * (h b (u j) - h b (v j))) (prodLaw Q m) :=
      ((integrable_const (h b (u j))).sub (hcoord_int j)).const_mul _
    have hφ_int : Integrable φ (prodLaw Q m) :=
      (integrable_finsetSum univ fun j _ => hterm_int j).div_const _
    have hφ_mean : ∫ v, φ v ∂(prodLaw Q m) = (∑ j : Fin m, signVal (ε j) * h b (u j)) / √m := by
      rw [integral_div, integral_finsetSum univ fun j _ => hterm_int j]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj_zero : ∫ v, h b (v j) ∂(prodLaw Q m) = 0 := by
        rw [mp_integral_comp (measurePreserving_eval (fun _ : Fin m => Q) j) (hInt b).aestronglyMeasurable,
          hZero b]
      rw [integral_const_mul, integral_sub (integrable_const _) (hcoord_int j), integral_const,
        probReal_univ, one_smul, hj_zero, sub_zero]
    rw [← hφ_mean]
    calc |∫ v, φ v ∂(prodLaw Q m)|
        ≤ ∫ v, |φ v| ∂(prodLaw Q m) := abs_integral_le_integral_abs
      _ ≤ ∫ v, V (swapSign ε (u, v)) ∂(prodLaw Q m) :=
          integral_mono hφ_int.abs hu_int fun v => by rw [hφ_eq v]; exact hVmaj _ b
  exact ⟨mM, hM0, hMint, hMeq, hMae⟩

end OuterHJ

/-! ## Gaussian multiplier inequality (vdV–W Lemma 2.9.1) -/

section GaussianMultiplier

/-- Vectors `g : Fin n → ℝ` whose absolute values are nonincreasing along permutation `π`. -/
private def descRegion {n : ℕ} (π : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
  {g | ∀ j : Fin n, ∀ h : j.val + 1 < n, |g (π ⟨j.val + 1, h⟩)| ≤ |g (π j)|}

private lemma measurableSet_descRegion {n : ℕ} (π : Equiv.Perm (Fin n)) :
    MeasurableSet (descRegion π) := by
  have heq : descRegion π = ⋂ j : Fin n, ⋂ (h : j.val + 1 < n),
      {g : Fin n → ℝ | |g (π ⟨j.val + 1, h⟩)| ≤ |g (π j)|} := by
    ext g; simp [descRegion]
  rw [heq]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun h =>
    measurableSet_le (measurable_pi_apply _).abs (measurable_pi_apply _).abs

private lemma exists_descRegion {n : ℕ} (g : Fin n → ℝ) :
    ∃ π : Equiv.Perm (Fin n), g ∈ descRegion π := by
  let π : Equiv.Perm (Fin n) := Tuple.sort (fun i : Fin n => OrderDual.toDual |g i|)
  refine ⟨π, fun j hj => ?_⟩
  have hmono := Tuple.monotone_sort (fun i : Fin n => OrderDual.toDual |g i|)
  have hle : (j : Fin n) ≤ ⟨j.val + 1, hj⟩ := Fin.mk_le_mk.mpr (Nat.le_succ _)
  exact hmono hle

/-- Disjoint measurable partition of `Fin n → ℝ` indexed by `Equiv.Perm (Fin n)`. -/
private def sortRegion {n : ℕ} (π : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
  let e := Fintype.equivFin (Equiv.Perm (Fin n))
  descRegion π \ ⋃ (σ : Equiv.Perm (Fin n)) (_ : e σ < e π), descRegion σ

private lemma measurableSet_sortRegion {n : ℕ} (π : Equiv.Perm (Fin n)) :
    MeasurableSet (sortRegion π) :=
  (measurableSet_descRegion π).diff
    (MeasurableSet.iUnion fun σ => MeasurableSet.iUnion fun _ => measurableSet_descRegion σ)

private lemma sortRegion_subset_desc {n : ℕ} (π : Equiv.Perm (Fin n)) :
    sortRegion π ⊆ descRegion π :=
  Set.sdiff_subset

private lemma sortRegion_disjoint {n : ℕ} :
    Pairwise (Function.onFun Disjoint (sortRegion (n := n))) := by
  let e := Fintype.equivFin (Equiv.Perm (Fin n))
  have aux {π σ : Equiv.Perm (Fin n)} (h : e π < e σ) : Disjoint (sortRegion π) (sortRegion σ) := by
    rw [Set.disjoint_left]
    intro g hgπ hgσ
    exact hgσ.2 (Set.mem_iUnion₂.mpr ⟨π, h, hgπ.1⟩)
  intro π σ hne
  rcases lt_or_gt_of_ne (e.injective.ne hne) with h | h
  · exact aux h
  · exact (aux h).symm

private lemma exists_unique_sortRegion {n : ℕ} (g : Fin n → ℝ) :
    ∃! π : Equiv.Perm (Fin n), g ∈ sortRegion π := by
  let e := Fintype.equivFin (Equiv.Perm (Fin n))
  obtain ⟨π₀, hπ₀⟩ := exists_descRegion g
  let S : Finset (Fin (Fintype.card (Equiv.Perm (Fin n)))) :=
    univ.filter fun r => g ∈ descRegion (e.symm r)
  have hne : S.Nonempty :=
    ⟨e π₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hπ₀⟩⟩
  let r := S.min' hne
  have hr_mem : g ∈ sortRegion (e.symm r) := by
    refine ⟨(Finset.mem_filter.mp (Finset.min'_mem S hne)).2, fun hU => ?_⟩
    obtain ⟨σ, hσlt, hσmem⟩ := Set.mem_iUnion₂.mp hU
    rw [Equiv.apply_symm_apply] at hσlt
    have hle := Finset.min'_le S (e σ)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hσmem⟩)
    exact hσlt.not_ge hle
  refine ⟨e.symm r, hr_mem, fun σ hσ => ?_⟩
  by_contra hne'
  exact Set.disjoint_left.mp (sortRegion_disjoint hne') hσ hr_mem

private lemma descRegion_antitone {n : ℕ} {π : Equiv.Perm (Fin n)} {g : Fin n → ℝ}
    (hg : g ∈ descRegion π) : Antitone (fun k : Fin n => |g (π k)|) := by
  intro i j hij
  induction hd : j.val - i.val generalizing i with
  | zero =>
    have heq : i = j := Fin.ext (by omega)
    rw [heq]
  | succ d ih =>
    have hi1 : i.val + 1 < n := by omega
    let i' : Fin n := ⟨i.val + 1, hi1⟩
    have hi'j : i' ≤ j := Fin.mk_le_mk.mpr (by omega)
    have hstep : |g (π i')| ≤ |g (π i)| := hg i hi1
    exact (ih hi'j (by simp [i']; omega)).trans hstep

/-- Adjacent gap of sorted absolute values along `π`. -/
private def gapAbs {n : ℕ} (π : Equiv.Perm (Fin n)) (k : Fin n) (g : Fin n → ℝ) : ℝ :=
  if h : k.val + 1 < n then |g (π k)| - |g (π ⟨k.val + 1, h⟩)| else |g (π k)|

private lemma measurable_gapAbs {n : ℕ} (π : Equiv.Perm (Fin n)) (k : Fin n) :
    Measurable (gapAbs π k) := by
  unfold gapAbs
  split_ifs
  · exact (measurable_pi_apply _).abs.sub (measurable_pi_apply _).abs
  · exact (measurable_pi_apply _).abs

private lemma integrable_gapAbs {n : ℕ} (π : Equiv.Perm (Fin n)) (k : Fin n) :
    Integrable (gapAbs π k) (stdGaussianPi n) := by
  unfold gapAbs
  split_ifs
  · exact (integrable_eval_stdGaussianPi _).abs.sub (integrable_eval_stdGaussianPi _).abs
  · exact (integrable_eval_stdGaussianPi _).abs

private lemma gapAbs_nonneg {n : ℕ} {π : Equiv.Perm (Fin n)} {g : Fin n → ℝ}
    (hg : g ∈ descRegion π) (k : Fin n) : 0 ≤ gapAbs π k g := by
  unfold gapAbs
  split_ifs with h
  · exact sub_nonneg.mpr (hg k h)
  · exact abs_nonneg _

/-- Exact telescoping of `gapAbs` from `j` to `n - 1`. -/
private lemma sum_gapAbs_ge {n : ℕ} (π : Equiv.Perm (Fin n)) (g : Fin n → ℝ) (j : Fin n) :
    ∑ k ∈ univ.filter (fun k : Fin n => j.val ≤ k.val), gapAbs π k g = |g (π j)| := by
  induction hd : n - 1 - j.val generalizing j with
  | zero =>
    have hjlast : j.val = n - 1 := by omega
    have hfilt : univ.filter (fun k : Fin n => j.val ≤ k.val) = {j} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hfilt, Finset.sum_singleton]
    have hnot : ¬ (j.val + 1 < n) := by omega
    simp [gapAbs, hnot]
  | succ d ih =>
    have hj1 : j.val + 1 < n := by omega
    let j' : Fin n := ⟨j.val + 1, hj1⟩
    have hfilt : univ.filter (fun k : Fin n => j.val ≤ k.val) =
        insert j (univ.filter (fun k : Fin n => j'.val ≤ k.val)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, j']
      omega
    have hnotin : j ∉ univ.filter (fun k : Fin n => j'.val ≤ k.val) := by
      simp [j']
    rw [hfilt, Finset.sum_insert hnotin, ih j' (by simp [j']; omega)]
    simp [gapAbs, hj1, j']

/-- Exact Abel summation along permutation `π`. -/
private lemma abel_sum {n : ℕ} (π : Equiv.Perm (Fin n)) (g a : Fin n → ℝ) :
    ∑ i : Fin n, |g i| * a i =
      ∑ k : Fin n, gapAbs π k g * ∑ j : Fin (k.val + 1), a (π ⟨j.val, by omega⟩) := by
  have h1 : ∑ i : Fin n, |g i| * a i = ∑ j : Fin n, |g (π j)| * a (π j) :=
    (Equiv.sum_comp π fun i => |g i| * a i).symm
  rw [h1]
  have h2 : ∑ j : Fin n, |g (π j)| * a (π j) =
      ∑ j : Fin n, ∑ k ∈ univ.filter (fun k : Fin n => j.val ≤ k.val),
        gapAbs π k g * a (π j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, sum_gapAbs_ge]
  rw [h2]
  have hswap :
      (∑ j : Fin n, ∑ k ∈ univ.filter (fun k : Fin n => j.val ≤ k.val),
        gapAbs π k g * a (π j)) =
      ∑ k : Fin n, ∑ j ∈ univ.filter (fun j : Fin n => j.val ≤ k.val),
        gapAbs π k g * a (π j) := by
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun j hj => ⟨j.val, Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2⟩)
    ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j _
    have := j.isLt
    have := k.isLt
    exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
  · intro _ _; rfl

/-- Fourth moment of standard Gaussian `gaussianReal 0 1`. -/
private def gaussFourthMoment : ℝ :=
  ∫ x : ℝ, |x| ^ 4 ∂(gaussianReal 0 1)

private lemma gaussFourthMoment_nonneg : 0 ≤ gaussFourthMoment :=
  integral_nonneg fun _ => by positivity

private lemma integrable_abs_pow_four_gaussianReal :
    Integrable (fun x : ℝ => |x| ^ 4) (gaussianReal 0 1) := by
  simpa [Real.norm_eq_abs] using (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow'

/-- Tail bound `P(|N(0,1)| > t) ≤ C₄ / t⁴` for `t > 0`. -/
private lemma gaussianReal_tail_le {t : ℝ} (ht : 0 < t) :
    (gaussianReal 0 1).real {x : ℝ | t < |x|} ≤ gaussFourthMoment / t ^ 4 := by
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun x : ℝ => (by positivity : 0 ≤ |x| ^ 4))
    integrable_abs_pow_four_gaussianReal (t ^ 4)
  have hsub : {x : ℝ | t < |x|} ⊆ {x : ℝ | t ^ 4 ≤ |x| ^ 4} := fun x hx =>
    pow_le_pow_left₀ ht.le hx.le 4
  have hmono : (gaussianReal 0 1).real {x : ℝ | t < |x|} ≤
      (gaussianReal 0 1).real {x : ℝ | t ^ 4 ≤ |x| ^ 4} :=
    measureReal_mono hsub
  rw [le_div_iff₀ (by positivity : 0 < t ^ 4)]
  calc (gaussianReal 0 1).real {x : ℝ | t < |x|} * t ^ 4
      ≤ (gaussianReal 0 1).real {x : ℝ | t ^ 4 ≤ |x| ^ 4} * t ^ 4 :=
        mul_le_mul_of_nonneg_right hmono (by positivity)
    _ = t ^ 4 * (gaussianReal 0 1).real {x : ℝ | t ^ 4 ≤ |x| ^ 4} := mul_comm _ _
    _ ≤ gaussFourthMoment := hmarkov

/-- Exact `L_{2,1}` multiplier integral bound on `stdGaussianPi n` (vdV–W Lemma 2.9.1). -/
private lemma gaussian_l21_bound (n : ℕ) [NeZero n] :
    let sumSqrtGap : (Fin n → ℝ) → ℝ := fun g =>
      ∑ π : Equiv.Perm (Fin n),
        (sortRegion π).indicator (fun g => ∑ k : Fin n, √((k.val + 1 : ℕ) : ℝ) * gapAbs π k g) g
    ∫ g, sumSqrtGap g / √n ∂(stdGaussianPi n) ≤ 1 + √gaussFourthMoment := by
  intro sumSqrtGap
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hr_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hSSG_nn (g : Fin n → ℝ) : 0 ≤ sumSqrtGap g := by
    refine Finset.sum_nonneg fun π _ => ?_
    by_cases hg : g ∈ sortRegion π
    · rw [Set.indicator_of_mem hg]
      exact Finset.sum_nonneg fun k _ =>
        mul_nonneg (Real.sqrt_nonneg _) (gapAbs_nonneg (sortRegion_subset_desc π hg) k)
    · rw [Set.indicator_of_notMem hg]
  have hSSG_int : Integrable sumSqrtGap (stdGaussianPi n) :=
    integrable_finsetSum univ fun π _ =>
      (integrable_finsetSum univ fun k _ =>
        (integrable_gapAbs π k).const_mul _).indicator (measurableSet_sortRegion π)
  -- Count of coordinates exceeding `t`
  let countGT : (Fin n → ℝ) → ℝ → ℕ := fun g t => (univ.filter fun i : Fin n => t < |g i|).card
  have mCount : Measurable (fun p : (Fin n → ℝ) × ℝ => ENNReal.ofReal √(countGT p.1 p.2 : ℝ)) := by
    have hsum : (fun p : (Fin n → ℝ) × ℝ => (countGT p.1 p.2 : ℝ)) =
        fun p => ∑ i : Fin n, {q : (Fin n → ℝ) × ℝ | q.2 < |q.1 i|}.indicator (fun _ => (1 : ℝ)) p := by
      funext ⟨g, t⟩
      simp only [countGT, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : t < |g i| <;> simp [hi]
    have mReal : Measurable (fun p : (Fin n → ℝ) × ℝ => (countGT p.1 p.2 : ℝ)) := by
      rw [hsum]
      exact Finset.measurable_fun_sum univ fun i _ =>
        measurable_const.indicator
          (measurableSet_lt measurable_snd ((measurable_pi_apply i).comp measurable_fst).abs)
    exact mReal.sqrt.ennreal_ofReal
  -- Pointwise bound by `∫⁻ t in Ioi 0, √(countGT g t) dt`
  have hpt (g : Fin n → ℝ) :
      ENNReal.ofReal (sumSqrtGap g) ≤
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal √(countGT g t : ℝ) ∂volume := by
    obtain ⟨π, hπ, hπ_uniq⟩ := exists_unique_sortRegion g
    have hsum_eq : sumSqrtGap g = ∑ k : Fin n, √((k.val + 1 : ℕ) : ℝ) * gapAbs π k g := by
      dsimp only [sumSqrtGap]
      rw [Finset.sum_eq_single π]
      · exact Set.indicator_of_mem hπ _
      · intro σ _ hσ
        exact Set.indicator_of_notMem (fun h => hσ (hπ_uniq σ h)) _
      · intro h; exact absurd (Finset.mem_univ π) h
    rw [hsum_eq]
    have hdesc := sortRegion_subset_desc π hπ
    have hanti := descRegion_antitone hdesc
    let hi (k : Fin n) : ℝ := |g (π k)|
    let lo (k : Fin n) : ℝ := if h : k.val + 1 < n then |g (π ⟨k.val + 1, h⟩)| else 0
    let I (k : Fin n) : Set ℝ := Set.Ioo (lo k) (hi k)
    have hlo_nn (k : Fin n) : 0 ≤ lo k := by unfold lo; split_ifs <;> positivity
    have hgap_eq (k : Fin n) : gapAbs π k g = hi k - lo k := by
      unfold gapAbs hi lo; split_ifs <;> ring
    have hI_sub (k : Fin n) : I k ⊆ Set.Ioi (0 : ℝ) := fun t ht => (hlo_nn k).trans_lt ht.1
    have hI_disj : Pairwise (Function.onFun Disjoint I) := by
      have aux {k₁ k₂ : Fin n} (hk : k₁ < k₂) : Disjoint (I k₁) (I k₂) := by
        rw [Set.disjoint_left]
        intro t ht₁ ht₂
        have hk1 : k₁.val + 1 < n := by omega
        have hle : hi k₂ ≤ lo k₁ := by
          simp only [hi, lo, hk1, ↓reduceDIte]
          exact hanti (Fin.mk_le_mk.mpr (by omega))
        linarith [ht₁.1, ht₂.2]
      intro k₁ k₂ hne
      exact (lt_or_gt_of_ne hne).elim aux fun h => (aux h).symm
    have hcount_on (k : Fin n) {t : ℝ} (ht : t ∈ I k) : countGT g t = k.val + 1 := by
      have hcard : countGT g t = (univ.filter fun j : Fin n => t < |g (π j)|).card := by
        refine Finset.card_bij (fun i _ => π.symm i) ?_ ?_ ?_
        · intro i hi
          have hi' := (Finset.mem_filter.mp hi).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hi'⟩
        · intro i₁ _ i₂ _ h; exact π.symm.injective h
        · intro j hj
          exact ⟨π j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩,
            π.symm_apply_apply j⟩
      rw [hcard]
      have hfilt : (univ.filter fun j : Fin n => t < |g (π j)|) = prefixSet n (k.val + 1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, prefixSet]
        constructor
        · intro hlt
          by_contra! hge
          have hk1 : k.val + 1 < n := by omega
          have hle : |g (π j)| ≤ lo k := by
            simp only [lo, hk1, ↓reduceDIte]
            exact hanti (Fin.mk_le_mk.mpr hge)
          linarith [ht.1]
        · intro hlt
          have hle : hi k ≤ |g (π j)| := hanti (Fin.mk_le_mk.mpr (by omega))
          exact ht.2.trans_le hle
      rw [hfilt]
      have hbij : (prefixSet n (k.val + 1)).card = (Finset.range (k.val + 1)).card := by
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro m hm
          have hmlt := Finset.mem_range.mp hm
          exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmlt⟩, rfl⟩
      rw [hbij, Finset.card_range]
    have hterm (k : Fin n) :
        ENNReal.ofReal (√((k.val + 1 : ℕ) : ℝ) * gapAbs π k g) =
          ∫⁻ t in I k, ENNReal.ofReal √(countGT g t : ℝ) ∂volume := by
      rw [hgap_eq k, ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.volume_Ioo]
      calc ENNReal.ofReal √((k.val + 1 : ℕ) : ℝ) * volume (I k)
          = ∫⁻ _ in I k, ENNReal.ofReal √((k.val + 1 : ℕ) : ℝ) ∂volume := by
            rw [setLIntegral_const]
        _ = ∫⁻ t in I k, ENNReal.ofReal √(countGT g t : ℝ) ∂volume :=
            setLIntegral_congr_fun measurableSet_Ioo fun t ht => by rw [hcount_on k ht]
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (Real.sqrt_nonneg _) (gapAbs_nonneg hdesc k)]
    simp_rw [hterm]
    have hU : ∫⁻ t in ⋃ k : Fin n, I k, ENNReal.ofReal √(countGT g t : ℝ) ∂volume =
        ∑ k : Fin n, ∫⁻ t in I k, ENNReal.ofReal √(countGT g t : ℝ) ∂volume := by
      rw [lintegral_iUnion (fun k => measurableSet_Ioo) hI_disj, tsum_fintype]
    rw [← hU]
    exact lintegral_mono_set (Set.iUnion_subset hI_sub)
  -- Tonelli swap on `stdGaussianPi n × volume.restrict (Ioi 0)`
  have htonelli :
      ∫⁻ g, ENNReal.ofReal (sumSqrtGap g) ∂(stdGaussianPi n) ≤
        ∫⁻ t in Set.Ioi (0 : ℝ),
          (∫⁻ g, ENNReal.ofReal √(countGT g t : ℝ) ∂(stdGaussianPi n)) ∂volume := by
    calc ∫⁻ g, ENNReal.ofReal (sumSqrtGap g) ∂(stdGaussianPi n)
        ≤ ∫⁻ g, (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal √(countGT g t : ℝ) ∂volume)
            ∂(stdGaussianPi n) := lintegral_mono hpt
      _ = ∫⁻ t in Set.Ioi (0 : ℝ),
            (∫⁻ g, ENNReal.ofReal √(countGT g t : ℝ) ∂(stdGaussianPi n)) ∂volume :=
          lintegral_lintegral_swap mCount.aemeasurable
  -- Inner bound for each `t > 0` via AM-GM (no Jensen API needed)
  let p : ℝ → ℝ := fun t => (gaussianReal 0 1).real {x : ℝ | t < |x|}
  have hinner (t : ℝ) :
      ∫⁻ g, ENNReal.ofReal √(countGT g t : ℝ) ∂(stdGaussianPi n) ≤
        ENNReal.ofReal (√n * √(p t)) := by
    have hcount_eq (g : Fin n → ℝ) :
        (countGT g t : ℝ) = ∑ i : Fin n, {w : Fin n → ℝ | t < |w i|}.indicator (fun _ => (1 : ℝ)) g := by
      simp only [countGT, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : t < |g i| <;> simp [hi]
    have hcount_int : Integrable (fun g => (countGT g t : ℝ)) (stdGaussianPi n) := by
      simp_rw [hcount_eq]
      exact integrable_finsetSum univ fun i _ =>
        (integrable_const (1 : ℝ)).indicator (measurableSet_lt measurable_const (measurable_pi_apply i).abs)
    have hcount_mean : ∫ g, (countGT g t : ℝ) ∂(stdGaussianPi n) = (n : ℝ) * p t := by
      simp_rw [hcount_eq]
      rw [integral_finsetSum univ fun i _ =>
        (integrable_const (1 : ℝ)).indicator (measurableSet_lt measurable_const (measurable_pi_apply i).abs)]
      have heach (i : Fin n) :
          ∫ g, {w : Fin n → ℝ | t < |w i|}.indicator (fun _ => (1 : ℝ)) g ∂(stdGaussianPi n) = p t := by
        rw [integral_indicator_const (1 : ℝ) (measurableSet_lt measurable_const (measurable_pi_apply i).abs),
          smul_eq_mul, mul_one]
        have mp := measurePreserving_eval_stdGaussianPi (n := n) i
        have hpre : {w : Fin n → ℝ | t < |w i|} = (fun w : Fin n → ℝ => w i) ⁻¹' {x : ℝ | t < |x|} := rfl
        rw [hpre]
        exact congrArg ENNReal.toReal
          (mp.measure_preimage (measurableSet_lt measurable_const measurable_id.abs).nullMeasurableSet)
      simp_rw [heach]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsqrt_int : Integrable (fun g => √(countGT g t : ℝ)) (stdGaussianPi n) := by
      refine (integrable_const √(n : ℝ)).mono' ?_ (ae_of_all _ fun g => ?_)
      · exact (mCount.comp (measurable_id.prodMk measurable_const)).ennreal_toReal.aestronglyMeasurable.congr
          (ae_of_all _ fun g => ENNReal.toReal_ofReal (Real.sqrt_nonneg _))
      · rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt (Nat.cast_le.mpr (by
          calc countGT g t ≤ (univ : Finset (Fin n)).card := Finset.card_filter_le _ _
            _ = n := by simp))
    have hsqrt_le : ∫ g, √(countGT g t : ℝ) ∂(stdGaussianPi n) ≤ √n * √(p t) := by
      have hp_nn : 0 ≤ p t := measureReal_nonneg
      rw [← Real.sqrt_mul hn_pos.le]
      rcases (mul_nonneg hn_pos.le hp_nn).eq_or_lt with h0 | hpos
      · have hae : ∀ᵐ g ∂(stdGaussianPi n), (countGT g t : ℝ) = 0 :=
          (integral_eq_zero_iff_of_nonneg (fun g => Nat.cast_nonneg _) hcount_int).mp
            (hcount_mean.trans h0.symm)
        have hzero : ∫ g, √(countGT g t : ℝ) ∂(stdGaussianPi n) = 0 := by
          refine integral_eq_zero_of_ae ?_
          filter_upwards [hae] with g hg
          simp [hg]
        rw [hzero]
        exact Real.sqrt_nonneg _
      · let c := √((n : ℝ) * p t)
        have hc : 0 < c := Real.sqrt_pos.mpr hpos
        have hpt_amgm (g : Fin n → ℝ) :
            √(countGT g t : ℝ) ≤ ((countGT g t : ℝ) / c + c) / 2 := by
          have hsq : √(countGT g t : ℝ) ^ 2 = (countGT g t : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
          have hdiff : 0 ≤ (√(countGT g t : ℝ) - c) ^ 2 := sq_nonneg _
          have hmul : 2 * c * √(countGT g t : ℝ) ≤ (countGT g t : ℝ) + c ^ 2 := by nlinarith
          have hdiv := div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ 2 * c)
          calc √(countGT g t : ℝ) = 2 * c * √(countGT g t : ℝ) / (2 * c) := by
                field_simp [hc.ne']
            _ ≤ ((countGT g t : ℝ) + c ^ 2) / (2 * c) := hdiv
            _ = ((countGT g t : ℝ) / c + c) / 2 := by field_simp [hc.ne']
        have hrhs_int : Integrable (fun g => ((countGT g t : ℝ) / c + c) / 2) (stdGaussianPi n) :=
          ((hcount_int.div_const c).add (integrable_const c)).div_const 2
        calc ∫ g, √(countGT g t : ℝ) ∂(stdGaussianPi n)
            ≤ ∫ g, ((countGT g t : ℝ) / c + c) / 2 ∂(stdGaussianPi n) :=
              integral_mono hsqrt_int hrhs_int hpt_amgm
          _ = (((n : ℝ) * p t) / c + c) / 2 := by
              rw [integral_div, integral_add (hcount_int.div_const c) (integrable_const c),
                integral_div, hcount_mean, integral_const, probReal_univ, one_smul]
          _ = c := by
              have hcsq : c ^ 2 = (n : ℝ) * p t := Real.sq_sqrt hpos.le
              field_simp [hc.ne']
              nlinarith
    rw [← ofReal_integral_eq_lintegral_ofReal hsqrt_int (ae_of_all _ fun _ => Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hsqrt_le
  -- Bound `∫⁻ t in Ioi 0, ENNReal.ofReal (√n * √(p t)) dt`
  have houter :
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (√n * √(p t)) ∂volume ≤
        ENNReal.ofReal (√n * (1 + √gaussFourthMoment)) := by
    have hsplit_Ioi : Set.Ioi (0 : ℝ) ⊆ Set.Ioc 0 1 ∪ Set.Ioi 1 := by
      intro t ht
      rcases le_or_gt t 1 with h | h
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr h
    have h1 : ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (√n * √(p t)) ∂volume ≤
        ENNReal.ofReal √n := by
      calc ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (√n * √(p t)) ∂volume
          ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal √n ∂volume := by
            refine setLIntegral_mono' measurableSet_Ioc fun t _ => ?_
            refine ENNReal.ofReal_le_ofReal ?_
            have hp1 : p t ≤ 1 := measureReal_le_one
            calc √n * √(p t) ≤ √n * √1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hp1) hr_pos.le
              _ = √n := by simp
        _ = ENNReal.ofReal √n * volume (Set.Ioc (0 : ℝ) 1) := setLIntegral_const _ _
        _ = ENNReal.ofReal √n := by rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
    have h2 : ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (√n * √(p t)) ∂volume ≤
        ENNReal.ofReal (√n * √gaussFourthMoment) := by
      have hint_rpow : ∫ t in Set.Ioi (1 : ℝ), t ^ (-2 : ℝ) ∂volume = 1 := by
        rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)]
        norm_num
      have hlint_rpow : ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-2 : ℝ)) ∂volume = 1 := by
        have hint : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioi 1) volume :=
          integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
            Real.rpow_nonneg (zero_le_one.trans (le_of_lt ht)) _), hint_rpow, ENNReal.ofReal_one]
      calc ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (√n * √(p t)) ∂volume
          ≤ ∫⁻ t in Set.Ioi (1 : ℝ),
              ENNReal.ofReal (√n * √gaussFourthMoment) * ENNReal.ofReal (t ^ (-2 : ℝ)) ∂volume := by
            refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
            have ht_pos : 0 < t := zero_lt_one.trans ht
            rw [← ENNReal.ofReal_mul (mul_nonneg hr_pos.le (Real.sqrt_nonneg _))]
            refine ENNReal.ofReal_le_ofReal ?_
            have hpt_le : √(p t) ≤ √gaussFourthMoment * t ^ (-2 : ℝ) := by
              calc √(p t) ≤ √(gaussFourthMoment / t ^ 4) :=
                    Real.sqrt_le_sqrt (gaussianReal_tail_le ht_pos)
                _ = √gaussFourthMoment / √(t ^ 4) := Real.sqrt_div gaussFourthMoment_nonneg _
                _ = √gaussFourthMoment / t ^ 2 := by
                    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg t)]
                _ = √gaussFourthMoment * t ^ (-2 : ℝ) := by
                    rw [Real.rpow_neg ht_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
                      Real.rpow_natCast, div_eq_mul_inv]
            calc √n * √(p t) ≤ √n * (√gaussFourthMoment * t ^ (-2 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hpt_le hr_pos.le
              _ = √n * √gaussFourthMoment * t ^ (-2 : ℝ) := by ring
        _ = ENNReal.ofReal (√n * √gaussFourthMoment) *
              ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-2 : ℝ)) ∂volume :=
            lintegral_const_mul _ ((measurable_id.pow_const (-2 : ℝ)).ennreal_ofReal)
        _ = ENNReal.ofReal (√n * √gaussFourthMoment) := by rw [hlint_rpow, mul_one]
    calc ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (√n * √(p t)) ∂volume
        ≤ (∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (√n * √(p t)) ∂volume) +
            (∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (√n * √(p t)) ∂volume) :=
          (lintegral_mono_set hsplit_Ioi).trans (lintegral_union_le _ _ _)
      _ ≤ ENNReal.ofReal √n + ENNReal.ofReal (√n * √gaussFourthMoment) := add_le_add h1 h2
      _ = ENNReal.ofReal (√n * (1 + √gaussFourthMoment)) := by
          rw [← ENNReal.ofReal_add hr_pos.le (mul_nonneg hr_pos.le (Real.sqrt_nonneg _))]
          ring_nf
  -- Convert back to Bochner integral and divide by `√n`
  have hfinal_lint : ∫⁻ g, ENNReal.ofReal (sumSqrtGap g) ∂(stdGaussianPi n) ≤
      ENNReal.ofReal (√n * (1 + √gaussFourthMoment)) :=
    htonelli.trans ((setLIntegral_mono' measurableSet_Ioi fun t _ => hinner t).trans houter)
  rw [← ofReal_integral_eq_lintegral_ofReal hSSG_int (ae_of_all _ hSSG_nn)] at hfinal_lint
  have hreal : ∫ g, sumSqrtGap g ∂(stdGaussianPi n) ≤ √n * (1 + √gaussFourthMoment) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hr_pos.le (by positivity))).mp hfinal_lint
  rw [integral_div]
  exact (div_le_iff₀ hr_pos).mpr (by linarith)

private lemma max_div_sqrt_le_pow4 {n : ℕ} [NeZero n] {c : ℝ} (hc : 0 < c) (g : Fin n → ℝ) :
    (⨆ i : Fin n, |g i|) / √n ≤ c + (∑ i : Fin n, |g i| ^ 4) / (c ^ 3 * (n : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hr_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hc3 : 0 < c ^ 3 := pow_pos hc 3
  let a : ℝ := (⨆ i : Fin n, |g i|) / √n
  have ha_nn : 0 ≤ a := div_nonneg ((abs_nonneg (g 0)).trans
    (le_ciSup (f := fun i : Fin n => |g i|) (Set.finite_range _).bddAbove 0)) hr_pos.le
  have ha_le : a ≤ c + a ^ 4 / c ^ 3 := by
    rcases le_or_gt a c with h | h
    · exact h.trans (le_add_of_nonneg_right (div_nonneg (pow_nonneg ha_nn 4) hc3.le))
    · have hcube : c ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ hc.le h.le 3
      have h1 : a ≤ a ^ 4 / c ^ 3 := by
        rw [le_div_iff₀ hc3]
        calc a * c ^ 3 ≤ a * a ^ 3 := mul_le_mul_of_nonneg_left hcube ha_nn
          _ = a ^ 4 := by ring
      exact h1.trans (le_add_of_nonneg_left hc.le)
  have ha4 : a ^ 4 ≤ (∑ i : Fin n, |g i| ^ 4) / (n : ℝ) ^ 2 := by
    change ((⨆ i : Fin n, |g i|) / √n) ^ 4 ≤ _
    rw [div_pow, show (√(n : ℝ)) ^ 4 = ((√(n : ℝ)) ^ 2) ^ 2 by ring, Real.sq_sqrt hn_pos.le]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun i : Fin n => |g i|)
    rw [← hj]
    exact Finset.single_le_sum (f := fun i : Fin n => |g i| ^ 4)
      (fun i _ => pow_nonneg (abs_nonneg (g i)) 4) (Finset.mem_univ j)
  calc a ≤ c + a ^ 4 / c ^ 3 := ha_le
    _ ≤ c + ((∑ i : Fin n, |g i| ^ 4) / (n : ℝ) ^ 2) / c ^ 3 :=
        add_le_add le_rfl (div_le_div_of_nonneg_right ha4 hc3.le)
    _ = c + (∑ i : Fin n, |g i| ^ 4) / (c ^ 3 * (n : ℝ) ^ 2) := by
        rw [div_div, mul_comm ((n : ℝ) ^ 2)]

/-- `𝔼[max_{i < n} |g_i| / √n] → 0` for `g ~ stdGaussianPi n`, via fourth moments. -/
private lemma gaussian_max_div_sqrt_eventually_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∫ g, (⨆ i : Fin n, |g i|) / √n ∂(stdGaussianPi n) < ε := by
  let c : ℝ := ε / 2
  have hc : 0 < c := half_pos hε
  have hc3 : 0 < c ^ 3 := pow_pos hc 3
  have hlim : Tendsto (fun n : ℕ => gaussFourthMoment / (c ^ 3 * (n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop hc3)
  filter_upwards [eventually_gt_atTop 0, hlim.eventually_lt_const hc] with n hn hsmall
  have : NeZero n := ⟨hn.ne'⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hpow4_int (i : Fin n) : Integrable (fun g : Fin n → ℝ => |g i| ^ 4) (stdGaussianPi n) := by
    simpa [Real.norm_eq_abs] using (memLp_eval_stdGaussianPi (n := n) i 4).integrable_norm_pow'
  have hpow4_eq (i : Fin n) : ∫ g, |g i| ^ 4 ∂(stdGaussianPi n) = gaussFourthMoment :=
    mp_integral_comp (g := fun x : ℝ => |x| ^ 4) (measurePreserving_eval_stdGaussianPi i)
      integrable_abs_pow_four_gaussianReal.aestronglyMeasurable
  have hsum_int : Integrable (fun g : Fin n → ℝ => ∑ i : Fin n, |g i| ^ 4) (stdGaussianPi n) :=
    integrable_finsetSum univ fun i _ => hpow4_int i
  have hdom_int : Integrable
      (fun g : Fin n → ℝ => c + (∑ i : Fin n, |g i| ^ 4) / (c ^ 3 * (n : ℝ) ^ 2))
      (stdGaussianPi n) :=
    (integrable_const c).add (hsum_int.div_const _)
  have hlhs_int : Integrable (fun g : Fin n → ℝ => (⨆ i : Fin n, |g i|) / √n) (stdGaussianPi n) :=
    hdom_int.mono' ((Measurable.iSup fun i => (measurable_pi_apply i).abs).div_const _).aestronglyMeasurable
      (ae_of_all _ fun g => by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg ((abs_nonneg (g 0)).trans
          (le_ciSup (f := fun i : Fin n => |g i|) (Set.finite_range _).bddAbove 0)) hr_pos.le)]
        exact max_div_sqrt_le_pow4 hc g)
  calc ∫ g, (⨆ i : Fin n, |g i|) / √n ∂(stdGaussianPi n)
      ≤ ∫ g, (c + (∑ i : Fin n, |g i| ^ 4) / (c ^ 3 * (n : ℝ) ^ 2)) ∂(stdGaussianPi n) :=
        integral_mono hlhs_int hdom_int (max_div_sqrt_le_pow4 hc)
    _ = c + (n : ℝ) * gaussFourthMoment / (c ^ 3 * (n : ℝ) ^ 2) := by
        rw [integral_add (integrable_const c) (hsum_int.div_const _), integral_const,
          probReal_univ, one_smul, integral_div, integral_finsetSum univ fun i _ => hpow4_int i]
        simp_rw [hpow4_eq]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = c + gaussFourthMoment / (c ^ 3 * (n : ℝ)) := by
        congr 1
        rw [sq, ← mul_assoc, mul_comm (c ^ 3 * (n : ℝ)) (n : ℝ),
          mul_div_mul_left _ _ hn_pos.ne']
    _ < c + c := add_lt_add_of_le_of_lt le_rfl hsmall
    _ = ε := add_halves ε

/-- Gaussian multiplier inequality (vdV–W Lemma 2.9.1) on `(prodLaw Q n).prod (stdGaussianPi n)`:
combines symmetrized majorants for block sizes `n₀ ≤ m ≤ n` into a joint measurable majorant. -/
private lemma multiplier_majorant_on_prod [IsProbabilityMeasure Q] {B : Type*}
    {h : B → E → ℝ} {G : E → ℝ}
    (hInt : ∀ b, Integrable (h b) Q) (hZero : ∀ b, ∫ z, h b z ∂Q = 0)
    (hb : ∀ b z, |h b z| ≤ G z) (hG0 : ∀ z, 0 ≤ G z) (hGint : Integrable G Q)
    {n₀ n : ℕ} (hn₀ : 1 ≤ n₀) (hn : n₀ ≤ n) {η : ℝ} (hη : 0 ≤ η)
    (hV : ∀ m : ℕ, n₀ ≤ m → m ≤ n →
      ∃ V : (Fin m → E × E) → ℝ,
        Measurable V ∧ (∀ z, 0 ≤ V z) ∧ Integrable V (prodLaw (Q.prod Q) m) ∧
        (∀ z, ∀ b : B, |(∑ j : Fin m, symGap h b (z j)) / √m| ≤ V z) ∧
        (∫ z, V z ∂(prodLaw (Q.prod Q) m)) ≤ η) :
    ∃ H : (Fin n → E) × (Fin n → ℝ) → ℝ,
      Integrable H ((prodLaw Q n).prod (stdGaussianPi n)) ∧
      (∀ᵐ y ∂((prodLaw Q n).prod (stdGaussianPi n)), ∀ b : B,
        |(∑ i : Fin n, y.2 i * h b (y.1 i)) / √n| ≤ H y) ∧
      (∫ y, H y ∂((prodLaw Q n).prod (stdGaussianPi n))) ≤
        (n₀ : ℝ) * (∫ z, G z ∂Q) * (∫ g, (⨆ i : Fin n, |g i|) / √n ∂(stdGaussianPi n)) +
          (1 + √gaussFourthMoment) * η := by
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) hn
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hr_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
  -- Choose `V m` for each `n₀ ≤ m ≤ n`
  choose V mV hV0 hVint hVmaj hVmean using hV
  -- Desymmetrized majorant `M` on `Fin (k.val + 1) → E` when `n₀ ≤ k.val + 1`
  let permPrefix (π : Equiv.Perm (Fin n)) (k : Fin n) (x : Fin n → E) : Fin (k.val + 1) → E :=
    fun j => x (π ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩)
  have mp_permPrefix (π : Equiv.Perm (Fin n)) (k : Fin n) :
      MeasurePreserving (permPrefix π k) (prodLaw Q n) (prodLaw Q (k.val + 1)) := by
    let ι : Fin (k.val + 1) → Fin n := fun j => π ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩
    have hι : Function.Injective ι := fun j₁ j₂ h =>
      Fin.ext (by simpa using congrArg Fin.val (π.injective h))
    refine ⟨Measurable.of_eval fun j => measurable_pi_apply (ι j), ?_⟩
    have hind : iIndepFun (fun j : Fin (k.val + 1) => fun x : Fin n → E => x (ι j)) (prodLaw Q n) :=
      (iIndepFun_pi (μ := fun _ : Fin n => Q) (X := fun _ => id)
        (fun _ => aemeasurable_id)).precomp hι
    change Measure.map (fun x (j : Fin (k.val + 1)) => x (ι j)) (prodLaw Q n) =
      Measure.pi fun _ : Fin (k.val + 1) => Q
    simpa only [fun j => (measurePreserving_eval (fun _ : Fin n => Q) (ι j)).map_eq]
      using hind.map_fun_eq_pi_map fun j => (measurable_pi_apply (ι j)).aemeasurable
  let termX (π : Equiv.Perm (Fin n)) (ε : Fin n → Bool) (k : Fin n) (x : Fin n → E) : ℝ :=
    if hk : n₀ ≤ k.val + 1 then
      √((k.val + 1 : ℕ) : ℝ) *
        ∫ v, V (k.val + 1) hk k.isLt
          (swapSign (fun j : Fin (k.val + 1) => ε (π ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩))
            (permPrefix π k x, v))
          ∂(prodLaw Q (k.val + 1))
    else
      ∑ j : Fin (k.val + 1), G (x (π ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩))
  -- Properties of `termX π ε k`
  have htermX_props (π : Equiv.Perm (Fin n)) (ε : Fin n → Bool) (k : Fin n) :
      Integrable (termX π ε k) (prodLaw Q n) ∧
      (∀ᵐ x ∂(prodLaw Q n), ∀ b : B,
        |∑ j : Fin (k.val + 1), signVal (ε (π ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩)) *
          h b (x (π ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩))| ≤ termX π ε k x) ∧
      (∫ x, termX π ε k x ∂(prodLaw Q n)) ≤
        if n₀ ≤ k.val + 1 then √((k.val + 1 : ℕ) : ℝ) * η
        else (n₀ : ℝ) * ∫ z, G z ∂Q := by
    by_cases hk : n₀ ≤ k.val + 1
    · have : NeZero (k.val + 1) := ⟨Nat.succ_ne_zero k.val⟩
      let εk : Fin (k.val + 1) → Bool := fun j => ε (π ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩)
      obtain ⟨_, _, hMint, hMeq, hMae⟩ := desymmetrize_majorant (Q := Q) (m := k.val + 1)
        hInt hZero (mV (k.val + 1) hk k.isLt) (hV0 (k.val + 1) hk k.isLt)
        (hVint (k.val + 1) hk k.isLt) (hVmaj (k.val + 1) hk k.isLt) εk
      have hterm_eq : termX π ε k = fun x =>
          √((k.val + 1 : ℕ) : ℝ) *
            (fun u => ∫ v, V (k.val + 1) hk k.isLt (swapSign εk (u, v)) ∂(prodLaw Q (k.val + 1)))
              (permPrefix π k x) := by
        funext x; simp [termX, hk, εk]
      rw [hterm_eq]
      simp only [hk, ↓reduceIte]
      have mp := mp_permPrefix π k
      refine ⟨(mp.integrable_comp_of_integrable hMint).const_mul _, ?_, ?_⟩
      · have hae := mp.quasiMeasurePreserving.ae hMae
        filter_upwards [hae] with x hx b
        have hrk : 0 < √((k.val + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
        have hbx := hx b
        rw [abs_div, abs_of_pos hrk, div_le_iff₀ hrk, mul_comm] at hbx
        exact hbx
      · rw [integral_const_mul, mp_integral_comp mp hMint.aestronglyMeasurable, hMeq]
        exact mul_le_mul_of_nonneg_left (hVmean (k.val + 1) hk k.isLt) (Real.sqrt_nonneg _)
    · have hterm_eq : termX π ε k = fun x =>
          ∑ j : Fin (k.val + 1), G (x (π ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩)) := by
        funext x; simp [termX, hk]
      rw [hterm_eq]
      simp only [hk, ↓reduceIte]
      have hG_comp (j : Fin (k.val + 1)) :
          Integrable (fun x : Fin n → E => G (x (π ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩)))
            (prodLaw Q n) :=
        (measurePreserving_eval (fun _ : Fin n => Q)
          (π ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩)).integrable_comp_of_integrable hGint
      refine ⟨integrable_finsetSum univ fun j _ => hG_comp j, ?_, ?_⟩
      · refine ae_of_all _ fun x b => (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        have hsign : |signVal (ε (π ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩))| = 1 := by
          cases ε (π ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩) <;> simp [signVal]
        rw [abs_mul, hsign, one_mul]
        exact hb b _
      · rw [integral_finsetSum univ fun j _ => hG_comp j]
        have heach (j : Fin (k.val + 1)) :
            ∫ x, G (x (π ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩)) ∂(prodLaw Q n) = ∫ z, G z ∂Q :=
          mp_integral_comp (measurePreserving_eval (fun _ : Fin n => Q)
            (π ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩))
            hGint.aestronglyMeasurable
        simp_rw [heach]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Nat.le_of_lt (Nat.lt_of_not_ge hk))) (integral_nonneg hG0)
  -- Measurable cells `Cell π ε` partitioning `Fin n → ℝ`
  let cell (π : Equiv.Perm (Fin n)) (ε : Fin n → Bool) : Set (Fin n → ℝ) :=
    sortRegion π ∩ {g : Fin n → ℝ | ∀ i : Fin n, decide (0 ≤ g i) = ε i}
  have mCell (π : Equiv.Perm (Fin n)) (ε : Fin n → Bool) : MeasurableSet (cell π ε) := by
    have hsign_set : {g : Fin n → ℝ | ∀ i : Fin n, decide (0 ≤ g i) = ε i} =
        ⋂ i : Fin n, if ε i then {g | 0 ≤ g i} else {g | g i < 0} := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      refine forall_congr' fun i => ?_
      cases hεi : ε i <;> simp
    rw [show cell π ε = sortRegion π ∩ _ from rfl, hsign_set]
    refine (measurableSet_sortRegion π).inter (MeasurableSet.iInter fun i => ?_)
    split_ifs
    · exact measurableSet_le measurable_const (measurable_pi_apply i)
    · exact measurableSet_lt (measurable_pi_apply i) measurable_const
  -- Define the separated-product majorant `H`
  let H : (Fin n → E) × (Fin n → ℝ) → ℝ := fun y =>
    (∑ π : Equiv.Perm (Fin n), ∑ ε : Fin n → Bool, ∑ k : Fin n,
      termX π ε k y.1 * (cell π ε).indicator (gapAbs π k) y.2) / √n
  -- Joint integrability via `Integrable.mul_prod`
  have hterm_int (π : Equiv.Perm (Fin n)) (ε : Fin n → Bool) (k : Fin n) :
      Integrable (fun y : (Fin n → E) × (Fin n → ℝ) =>
        termX π ε k y.1 * (cell π ε).indicator (gapAbs π k) y.2)
        ((prodLaw Q n).prod (stdGaussianPi n)) :=
    (htermX_props π ε k).1.mul_prod ((integrable_gapAbs π k).indicator (mCell π ε))
  have hH_int : Integrable H ((prodLaw Q n).prod (stdGaussianPi n)) :=
    (integrable_finsetSum univ fun π _ =>
      integrable_finsetSum univ fun ε _ =>
        integrable_finsetSum univ fun k _ => hterm_int π ε k).div_const _
  -- Joint a.e. majorization
  have hH_ae : ∀ᵐ y ∂((prodLaw Q n).prod (stdGaussianPi n)), ∀ b : B,
      |(∑ i : Fin n, y.2 i * h b (y.1 i)) / √n| ≤ H y := by
    have hae_x : ∀ᵐ x ∂(prodLaw Q n), ∀ π : Equiv.Perm (Fin n), ∀ ε : Fin n → Bool, ∀ k : Fin n,
        ∀ b : B, |∑ j : Fin (k.val + 1), signVal (ε (π ⟨j.val, by omega⟩)) *
          h b (x (π ⟨j.val, by omega⟩))| ≤ termX π ε k x := by
      simp_rw [ae_all_iff]
      exact fun π ε k => (htermX_props π ε k).2.1
    have hae_prod := (measurePreserving_fst (μ := prodLaw Q n) (ν := stdGaussianPi n)).quasiMeasurePreserving.ae hae_x
    filter_upwards [hae_prod] with ⟨x, g⟩ hx b
    obtain ⟨π, hπ, hπ_uniq⟩ := exists_unique_sortRegion g
    let ε : Fin n → Bool := fun i => decide (0 ≤ g i)
    have hcell_mem : g ∈ cell π ε := ⟨hπ, fun _ => rfl⟩
    have hH_val : H (x, g) = (∑ k : Fin n, termX π ε k x * gapAbs π k g) / √n := by
      simp only [H]
      congr 1
      rw [Finset.sum_eq_single π]
      · rw [Finset.sum_eq_single ε]
        · refine Finset.sum_congr rfl fun k _ => by rw [Set.indicator_of_mem hcell_mem]
        · intro ε' _ hε'
          refine Finset.sum_eq_zero fun k _ => ?_
          have hnot : g ∉ cell π ε' := fun hmem => hε' (funext fun i => (hmem.2 i).symm)
          rw [Set.indicator_of_notMem hnot, mul_zero]
        · intro h; exact absurd (Finset.mem_univ ε) h
      · intro π' _ hπ'
        refine Finset.sum_eq_zero fun ε' _ => Finset.sum_eq_zero fun k _ => ?_
        have hnot : g ∉ cell π' ε' := fun hmem => hπ' (hπ_uniq π' hmem.1)
        rw [Set.indicator_of_notMem hnot, mul_zero]
      · intro h; exact absurd (Finset.mem_univ π) h
    rw [hH_val, abs_div, abs_of_pos hr_pos]
    refine div_le_div_of_nonneg_right ?_ hr_pos.le
    have hsign_mul (i : Fin n) : g i * h b (x i) = |g i| * (signVal (ε i) * h b (x i)) := by
      by_cases hgi : 0 ≤ g i
      · simp [ε, signVal, hgi, abs_of_nonneg hgi]
      · have hlt : g i < 0 := lt_of_not_ge hgi
        simp [ε, signVal, hgi, abs_of_neg hlt]
    simp_rw [hsign_mul]
    rw [abel_sum π g (fun i => signVal (ε i) * h b (x i))]
    refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    have hgap_nn := gapAbs_nonneg (sortRegion_subset_desc π hπ) k
    rw [abs_mul, abs_of_nonneg hgap_nn, mul_comm (termX π ε k x)]
    exact mul_le_mul_of_nonneg_left (hx π ε k b) hgap_nn
  -- Exact integral bound via `integral_prod_mul`
  have hH_mean : (∫ y, H y ∂((prodLaw Q n).prod (stdGaussianPi n))) ≤
      (n₀ : ℝ) * (∫ z, G z ∂Q) * (∫ g, (⨆ i : Fin n, |g i|) / √n ∂(stdGaussianPi n)) +
        (1 + √gaussFourthMoment) * η := by
    have hsum_eq :
        ∫ y, H y ∂((prodLaw Q n).prod (stdGaussianPi n)) =
          (∑ π : Equiv.Perm (Fin n), ∑ ε : Fin n → Bool, ∑ k : Fin n,
            (∫ x, termX π ε k x ∂(prodLaw Q n)) *
            (∫ g, (cell π ε).indicator (gapAbs π k) g ∂(stdGaussianPi n))) / √n := by
      simp only [H]
      rw [integral_div]
      congr 1
      rw [integral_finsetSum univ fun π _ =>
        integrable_finsetSum univ fun ε _ =>
          integrable_finsetSum univ fun k _ => hterm_int π ε k]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [integral_finsetSum univ fun ε _ =>
        integrable_finsetSum univ fun k _ => hterm_int π ε k]
      refine Finset.sum_congr rfl fun ε _ => ?_
      rw [integral_finsetSum univ fun k _ => hterm_int π ε k]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact integral_prod_mul (termX π ε k) ((cell π ε).indicator (gapAbs π k))
    have hgap_ind_nn (π : Equiv.Perm (Fin n)) (ε : Fin n → Bool) (k : Fin n) (g : Fin n → ℝ) :
        0 ≤ (cell π ε).indicator (gapAbs π k) g := by
      by_cases hg : g ∈ cell π ε
      · rw [Set.indicator_of_mem hg]
        exact gapAbs_nonneg (sortRegion_subset_desc π hg.1) k
      · rw [Set.indicator_of_notMem hg]
    have hupper :
        (∑ π : Equiv.Perm (Fin n), ∑ ε : Fin n → Bool, ∑ k : Fin n,
          (∫ x, termX π ε k x ∂(prodLaw Q n)) *
          (∫ g, (cell π ε).indicator (gapAbs π k) g ∂(stdGaussianPi n))) / √n ≤
        (n₀ : ℝ) * (∫ z, G z ∂Q) *
          (∫ g, (∑ π : Equiv.Perm (Fin n), ∑ ε : Fin n → Bool,
            ∑ k ∈ univ.filter (fun k : Fin n => ¬ n₀ ≤ k.val + 1),
              (cell π ε).indicator (gapAbs π k) g) / √n ∂(stdGaussianPi n)) +
        η * (∫ g, (∑ π : Equiv.Perm (Fin n), ∑ ε : Fin n → Bool,
            ∑ k ∈ univ.filter (fun k : Fin n => n₀ ≤ k.val + 1),
              √((k.val + 1 : ℕ) : ℝ) * (cell π ε).indicator (gapAbs π k) g) / √n
            ∂(stdGaussianPi n)) := by
      have hterm_le (π : Equiv.Perm (Fin n)) (ε : Fin n → Bool) (k : Fin n) :
          (∫ x, termX π ε k x ∂(prodLaw Q n)) *
            (∫ g, (cell π ε).indicator (gapAbs π k) g ∂(stdGaussianPi n)) ≤
          (if n₀ ≤ k.val + 1 then √((k.val + 1 : ℕ) : ℝ) * η else (n₀ : ℝ) * ∫ z, G z ∂Q) *
            (∫ g, (cell π ε).indicator (gapAbs π k) g ∂(stdGaussianPi n)) :=
        mul_le_mul_of_nonneg_right (htermX_props π ε k).2.2 (integral_nonneg (hgap_ind_nn π ε k))
      have h1 :
          ∑ π : Equiv.Perm (Fin n), ∑ ε : Fin n → Bool, ∑ k : Fin n,
            (∫ x, termX π ε k x ∂(prodLaw Q n)) *
              (∫ g, (cell π ε).indicator (gapAbs π k) g ∂(stdGaussianPi n)) ≤
          ((n₀ : ℝ) * ∫ z, G z ∂Q) *
            (∑ π : Equiv.Perm (Fin n), ∑ ε : Fin n → Bool,
              ∑ k ∈ univ.filter (fun k : Fin n => ¬ n₀ ≤ k.val + 1),
                ∫ g, (cell π ε).indicator (gapAbs π k) g ∂(stdGaussianPi n)) +
          η * (∑ π : Equiv.Perm (Fin n), ∑ ε : Fin n → Bool,
              ∑ k ∈ univ.filter (fun k : Fin n => n₀ ≤ k.val + 1),
                ∫ g, √((k.val + 1 : ℕ) : ℝ) * (cell π ε).indicator (gapAbs π k) g
                  ∂(stdGaussianPi n)) := by
        calc _ ≤ ∑ π : Equiv.Perm (Fin n), ∑ ε : Fin n → Bool, ∑ k : Fin n,
                (if n₀ ≤ k.val + 1 then √((k.val + 1 : ℕ) : ℝ) * η else (n₀ : ℝ) * ∫ z, G z ∂Q) *
                  (∫ g, (cell π ε).indicator (gapAbs π k) g ∂(stdGaussianPi n)) :=
              Finset.sum_le_sum fun π _ => Finset.sum_le_sum fun ε _ =>
                Finset.sum_le_sum fun k _ => hterm_le π ε k
          _ = _ := by
              have hsplit (π : Equiv.Perm (Fin n)) (ε : Fin n → Bool) :
                  (∑ k : Fin n,
                    (if n₀ ≤ k.val + 1 then √((k.val + 1 : ℕ) : ℝ) * η else (n₀ : ℝ) * ∫ z, G z ∂Q) *
                      (∫ g, (cell π ε).indicator (gapAbs π k) g ∂(stdGaussianPi n))) =
                  ((n₀ : ℝ) * ∫ z, G z ∂Q) *
                    (∑ k ∈ univ.filter (fun k : Fin n => ¬ n₀ ≤ k.val + 1),
                      ∫ g, (cell π ε).indicator (gapAbs π k) g ∂(stdGaussianPi n)) +
                  η * (∑ k ∈ univ.filter (fun k : Fin n => n₀ ≤ k.val + 1),
                      ∫ g, √((k.val + 1 : ℕ) : ℝ) * (cell π ε).indicator (gapAbs π k) g
                        ∂(stdGaussianPi n)) := by
                rw [← Finset.sum_filter_add_sum_filter_not univ (fun k : Fin n => n₀ ≤ k.val + 1),
                  add_comm, Finset.mul_sum, Finset.mul_sum]
                congr 1
                · refine Finset.sum_congr rfl fun k hk => ?_
                  simp [(Finset.mem_filter.mp hk).2]
                · refine Finset.sum_congr rfl fun k hk => ?_
                  simp only [(Finset.mem_filter.mp hk).2, ↓reduceIte, integral_const_mul]
                  ring
              simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
      -- Pull finite sums inside the `stdGaussianPi n` integrals
      have hpull1 :
          (∑ π : Equiv.Perm (Fin n), ∑ ε : Fin n → Bool,
            ∑ k ∈ univ.filter (fun k : Fin n => ¬ n₀ ≤ k.val + 1),
              ∫ g, (cell π ε).indicator (gapAbs π k) g ∂(stdGaussianPi n)) =
          ∫ g, (∑ π : Equiv.Perm (Fin n), ∑ ε : Fin n → Bool,
            ∑ k ∈ univ.filter (fun k : Fin n => ¬ n₀ ≤ k.val + 1),
              (cell π ε).indicator (gapAbs π k) g) ∂(stdGaussianPi n) := by
        symm
        rw [integral_finsetSum univ fun π _ =>
          integrable_finsetSum univ fun ε _ =>
            integrable_finsetSum _ fun k _ => (integrable_gapAbs π k).indicator (mCell π ε)]
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [integral_finsetSum univ fun ε _ =>
          integrable_finsetSum _ fun k _ => (integrable_gapAbs π k).indicator (mCell π ε)]
        refine Finset.sum_congr rfl fun ε _ => ?_
        exact integral_finsetSum _ fun k _ => (integrable_gapAbs π k).indicator (mCell π ε)
      have hpull2 :
          (∑ π : Equiv.Perm (Fin n), ∑ ε : Fin n → Bool,
            ∑ k ∈ univ.filter (fun k : Fin n => n₀ ≤ k.val + 1),
              ∫ g, √((k.val + 1 : ℕ) : ℝ) * (cell π ε).indicator (gapAbs π k) g
                ∂(stdGaussianPi n)) =
          ∫ g, (∑ π : Equiv.Perm (Fin n), ∑ ε : Fin n → Bool,
            ∑ k ∈ univ.filter (fun k : Fin n => n₀ ≤ k.val + 1),
              √((k.val + 1 : ℕ) : ℝ) * (cell π ε).indicator (gapAbs π k) g) ∂(stdGaussianPi n) := by
        symm
        rw [integral_finsetSum univ fun π _ =>
          integrable_finsetSum univ fun ε _ =>
            integrable_finsetSum _ fun k _ =>
              ((integrable_gapAbs π k).indicator (mCell π ε)).const_mul _]
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [integral_finsetSum univ fun ε _ =>
          integrable_finsetSum _ fun k _ =>
            ((integrable_gapAbs π k).indicator (mCell π ε)).const_mul _]
        refine Finset.sum_congr rfl fun ε _ => ?_
        exact integral_finsetSum _ fun k _ =>
          ((integrable_gapAbs π k).indicator (mCell π ε)).const_mul _
      rw [hpull1, hpull2] at h1
      calc _ ≤ _ / √n := div_le_div_of_nonneg_right h1 hr_pos.le
        _ = _ := by
            rw [add_div, mul_div_assoc, mul_div_assoc, ← integral_div, ← integral_div]
    -- Compare the two `g`-integrals with `max |g_i| / √n` and `sumSqrtGap / √n`
    have hbound1 :
        (∫ g, (∑ π : Equiv.Perm (Fin n), ∑ ε : Fin n → Bool,
          ∑ k ∈ univ.filter (fun k : Fin n => ¬ n₀ ≤ k.val + 1),
            (cell π ε).indicator (gapAbs π k) g) / √n ∂(stdGaussianPi n)) ≤
        ∫ g, (⨆ i : Fin n, |g i|) / √n ∂(stdGaussianPi n) := by
      have hintL : Integrable (fun g => (∑ π : Equiv.Perm (Fin n), ∑ ε : Fin n → Bool,
          ∑ k ∈ univ.filter (fun k : Fin n => ¬ n₀ ≤ k.val + 1),
            (cell π ε).indicator (gapAbs π k) g) / √n) (stdGaussianPi n) :=
        (integrable_finsetSum univ fun π _ =>
          integrable_finsetSum univ fun ε _ =>
            integrable_finsetSum _ fun k _ => (integrable_gapAbs π k).indicator (mCell π ε)).div_const _
      have hintR : Integrable (fun g : Fin n → ℝ => (⨆ i : Fin n, |g i|) / √n) (stdGaussianPi n) := by
        refine ((integrable_finsetSum univ fun i _ =>
          (integrable_eval_stdGaussianPi (n := n) i).abs).div_const √(n : ℝ)).mono'
          ((Measurable.iSup fun i => (measurable_pi_apply i).abs).div_const _).aestronglyMeasurable
          (ae_of_all _ fun g => ?_)
        have hnn : 0 ≤ (⨆ i : Fin n, |g i|) :=
          (abs_nonneg (g 0)).trans (le_ciSup (f := fun i : Fin n => |g i|) (Set.finite_range _).bddAbove 0)
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnn hr_pos.le)]
        refine div_le_div_of_nonneg_right ?_ hr_pos.le
        exact ciSup_le fun i => Finset.single_le_sum (f := fun j : Fin n => |g j|)
          (fun j _ => abs_nonneg (g j)) (Finset.mem_univ i)
      refine integral_mono hintL hintR fun g => div_le_div_of_nonneg_right ?_ hr_pos.le
      obtain ⟨π, hπ, hπ_uniq⟩ := exists_unique_sortRegion g
      let ε : Fin n → Bool := fun i => decide (0 ≤ g i)
      have hcell_mem : g ∈ cell π ε := ⟨hπ, fun _ => rfl⟩
      rw [Finset.sum_eq_single π]
      · rw [Finset.sum_eq_single ε]
        · calc ∑ k ∈ univ.filter (fun k : Fin n => ¬ n₀ ≤ k.val + 1),
                (cell π ε).indicator (gapAbs π k) g
              = ∑ k ∈ univ.filter (fun k : Fin n => ¬ n₀ ≤ k.val + 1), gapAbs π k g :=
                Finset.sum_congr rfl fun k _ => Set.indicator_of_mem hcell_mem _
            _ ≤ ∑ k : Fin n, gapAbs π k g :=
                Finset.sum_le_univ_sum_of_nonneg fun k =>
                  gapAbs_nonneg (sortRegion_subset_desc π hπ) k
            _ = |g (π 0)| := by
                have h0 : univ.filter (fun k : Fin n => (0 : Fin n).val ≤ k.val) = univ := by
                  ext k; simp
                simpa [h0] using sum_gapAbs_ge π g 0
            _ ≤ ⨆ i : Fin n, |g i| :=
                le_ciSup (f := fun i : Fin n => |g i|) (Set.finite_range _).bddAbove (π 0)
        · intro ε' _ hε'
          exact Finset.sum_eq_zero fun k _ => Set.indicator_of_notMem
            (fun (h : g ∈ cell π ε') => hε' (funext fun i => (h.2 i).symm)) _
        · intro h; exact absurd (Finset.mem_univ ε) h
      · intro π' _ hπ'
        exact Finset.sum_eq_zero fun ε' _ => Finset.sum_eq_zero fun k _ =>
          Set.indicator_of_notMem (fun (h : g ∈ cell π' ε') => hπ' (hπ_uniq π' h.1)) _
      · intro h; exact absurd (Finset.mem_univ π) h
    have hbound2 :
        (∫ g, (∑ π : Equiv.Perm (Fin n), ∑ ε : Fin n → Bool,
          ∑ k ∈ univ.filter (fun k : Fin n => n₀ ≤ k.val + 1),
            √((k.val + 1 : ℕ) : ℝ) * (cell π ε).indicator (gapAbs π k) g) / √n
          ∂(stdGaussianPi n)) ≤ 1 + √gaussFourthMoment := by
      let sumSqrtGap : (Fin n → ℝ) → ℝ := fun g =>
        ∑ π : Equiv.Perm (Fin n),
          (sortRegion π).indicator (fun g => ∑ k : Fin n, √((k.val + 1 : ℕ) : ℝ) * gapAbs π k g) g
      have hintL : Integrable (fun g => (∑ π : Equiv.Perm (Fin n), ∑ ε : Fin n → Bool,
          ∑ k ∈ univ.filter (fun k : Fin n => n₀ ≤ k.val + 1),
            √((k.val + 1 : ℕ) : ℝ) * (cell π ε).indicator (gapAbs π k) g) / √n)
          (stdGaussianPi n) :=
        (integrable_finsetSum univ fun π _ =>
          integrable_finsetSum univ fun ε _ =>
            integrable_finsetSum _ fun k _ =>
              ((integrable_gapAbs π k).indicator (mCell π ε)).const_mul _).div_const _
      have hintR : Integrable (fun g => sumSqrtGap g / √n) (stdGaussianPi n) :=
        (integrable_finsetSum univ fun π _ =>
          (integrable_finsetSum univ fun k _ =>
            (integrable_gapAbs π k).const_mul _).indicator (measurableSet_sortRegion π)).div_const _
      refine (integral_mono hintL hintR fun g => div_le_div_of_nonneg_right ?_ hr_pos.le).trans
        (gaussian_l21_bound n)
      obtain ⟨π, hπ, hπ_uniq⟩ := exists_unique_sortRegion g
      let ε : Fin n → Bool := fun i => decide (0 ≤ g i)
      have hcell_mem : g ∈ cell π ε := ⟨hπ, fun _ => rfl⟩
      have hrhs_val : sumSqrtGap g = ∑ k : Fin n, √((k.val + 1 : ℕ) : ℝ) * gapAbs π k g := by
        dsimp only [sumSqrtGap]
        rw [Finset.sum_eq_single π]
        · exact Set.indicator_of_mem hπ _
        · intro σ _ hσ; exact Set.indicator_of_notMem (fun h => hσ (hπ_uniq σ h)) _
        · intro h; exact absurd (Finset.mem_univ π) h
      rw [hrhs_val, Finset.sum_eq_single π]
      · rw [Finset.sum_eq_single ε]
        · calc ∑ k ∈ univ.filter (fun k : Fin n => n₀ ≤ k.val + 1),
                √((k.val + 1 : ℕ) : ℝ) * (cell π ε).indicator (gapAbs π k) g
              = ∑ k ∈ univ.filter (fun k : Fin n => n₀ ≤ k.val + 1),
                  √((k.val + 1 : ℕ) : ℝ) * gapAbs π k g :=
                Finset.sum_congr rfl fun k _ => by rw [Set.indicator_of_mem hcell_mem]
            _ ≤ ∑ k : Fin n, √((k.val + 1 : ℕ) : ℝ) * gapAbs π k g :=
                Finset.sum_le_univ_sum_of_nonneg fun k =>
                  mul_nonneg (Real.sqrt_nonneg _) (gapAbs_nonneg (sortRegion_subset_desc π hπ) k)
        · intro ε' _ hε'
          exact Finset.sum_eq_zero fun k _ => by
            rw [Set.indicator_of_notMem
              (fun (h : g ∈ cell π ε') => hε' (funext fun i => (h.2 i).symm)), mul_zero]
        · intro h; exact absurd (Finset.mem_univ ε) h
      · intro π' _ hπ'
        exact Finset.sum_eq_zero fun ε' _ => Finset.sum_eq_zero fun k _ => by
          rw [Set.indicator_of_notMem (fun (h : g ∈ cell π' ε') => hπ' (hπ_uniq π' h.1)), mul_zero]
      · intro h; exact absurd (Finset.mem_univ π) h
    rw [hsum_eq]
    refine hupper.trans ?_
    have hcoeff1 : 0 ≤ (n₀ : ℝ) * ∫ z, G z ∂Q :=
      mul_nonneg (Nat.cast_nonneg _) (integral_nonneg hG0)
    calc _ ≤ (n₀ : ℝ) * (∫ z, G z ∂Q) * (∫ g, (⨆ i : Fin n, |g i|) / √n ∂(stdGaussianPi n)) +
            η * (1 + √gaussFourthMoment) :=
          add_le_add (mul_le_mul_of_nonneg_left hbound1 hcoeff1)
            (mul_le_mul_of_nonneg_left hbound2 hη)
      _ = _ := by ring
  exact ⟨H, hH_int, hH_ae, hH_mean⟩

end GaussianMultiplier

/-! ## Product-law equicontinuity, centering split, and pullback to arbitrary `IID` -/

/-- Strict equicontinuity on the finite-sample product law `Q^{\otimes n}`.
Used internally as the common interface discharged by canonical product-coordinate
`Donsker` (without `Pointwise`) or by arbitrary-space `Donsker` with `Pointwise f`. -/
private def ProdEquicont (Q : Measure E) (f : A → E → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    (prodLaw Q n).real {x | ∃ a b, rhoSq Q f a b < δ ∧
      ε < |(∑ j : Fin n, (f a (x j) - ∫ z, f a z ∂Q)) / √n -
           (∑ j : Fin n, (f b (x j) - ∫ z, f b z ∂Q)) / √n|} < η

private lemma near_bounds [IsProbabilityMeasure Q]
    (mf : ∀ a, Measurable (f a)) (hdom : ∀ a z, |f a z| ≤ F z) (hF2 : MemLp F 2 Q)
    {δ : ℝ} (hδ : 0 ≤ δ) {a b : A} (hab : (∫ z, (f a z - f b z) ^ 2 ∂Q) ≤ δ ^ 2) :
    rhoSq Q f a b ≤ δ ^ 2 ∧ |∫ z, (f a z - f b z) ∂Q| ≤ δ := by
  have hmem (c : A) : MemLp (f c) 2 Q :=
    hF2.mono' (mf c).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hdom c z)
  have hsub : MemLp (fun z => f a z - f b z) 2 Q := (hmem a).sub (hmem b)
  have hvar := variance_eq_sub hsub
  have hnn : 0 ≤ variance (fun z => f a z - f b z) Q := variance_nonneg _ _
  have hsq_le : (∫ z, (f a z - f b z) ∂Q) ^ 2 ≤ δ ^ 2 := by
    simp only [Pi.pow_apply] at hvar
    linarith
  refine ⟨?_, ?_⟩
  · change variance (fun z => f a z - f b z) Q ≤ δ ^ 2
    rw [hvar]
    simp only [Pi.pow_apply]
    nlinarith [sq_nonneg (∫ z, (f a z - f b z) ∂Q)]
  · rw [← sq_abs] at hsq_le
    nlinarith [abs_nonneg (∫ z, (f a z - f b z) ∂Q)]

/-- Core multiplier theorem: product-law equicontinuity + square-integrable envelope produces
a joint measurable majorant on `Q^n × stdGaussianPi n`, which pulls back along any
`IID P Q Z` sample to `P × stdGaussian (EuclideanSpace ℝ (Fin n))` (vdV–W Cor 2.9.4 + Lemma 2.3.11). -/
private lemma multiplier_of_prodEquicont (iid : IID P Q Z)
    (mf : ∀ a, Measurable (f a)) (mF : Measurable F)
    (hdom : ∀ a z, |f a z| ≤ F z) (hF2 : MemLp F 2 Q)
    (heq : ProdEquicont Q f) :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∃ H : Ω × EuclideanSpace ℝ (Fin n) → ℝ,
        Integrable H (P.prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) ∧
        (∀ᵐ y ∂(P.prod (stdGaussian (EuclideanSpace ℝ (Fin n)))),
          ∀ a b, (∫ z, (f a z - f b z) ^ 2 ∂Q) ≤ δ ^ 2 →
            |⟪y.2, WithLp.toLp 2 (fun i : Fin n => f a (Z i y.1) / √n) -
                   WithLp.toLp 2 (fun i : Fin n => f b (Z i y.1) / √n)⟫| ≤ H y) ∧
        (∫ y, H y ∂(P.prod (stdGaussian (EuclideanSpace ℝ (Fin n))))) < ε := by
  let : IsProbabilityMeasure P := iid.probability
  let : IsProbabilityMeasure Q := iid.obsProbability
  intro ε hε
  rcases isEmpty_or_nonempty A with hA | hA
  · refine ⟨1, zero_lt_one, Eventually.of_forall fun n =>
      ⟨fun _ => 0, integrable_zero _ _ _, ae_of_all _ fun _ a => isEmptyElim a, by simpa using hε⟩⟩
  -- Nonempty `A` implies `0 ≤ F z` everywhere
  have hF0 (z : E) : 0 ≤ F z := (abs_nonneg _).trans (hdom (Classical.arbitrary A) z)
  have hFint : Integrable F Q := hF2.integrable one_le_two
  -- Centered difference envelope `G z = 2 * (F z + ∫ F dQ)`
  let G : E → ℝ := fun z => 2 * (F z + ∫ w, F w ∂Q)
  have mG : Measurable G := (mF.add measurable_const).const_mul 2
  have hG0 (z : E) : 0 ≤ G z := mul_nonneg (by norm_num) (add_nonneg (hF0 z) (integral_nonneg hF0))
  have hG2 : MemLp G 2 Q := (hF2.add (memLp_const _)).const_mul 2
  have hGint : Integrable G Q := hG2.integrable one_le_two
  -- Choose scale parameters
  let L : ℝ := 1 + √gaussFourthMoment
  have hL : 0 < L := by positivity
  let η : ℝ := ε / (4 * L)
  have hη : 0 < η := by positivity
  let ε_eq : ℝ := η / 24
  have hε_eq : 0 < ε_eq := by positivity
  obtain ⟨δ_eq, hδ_eq, heq_ev⟩ := heq ε_eq hε_eq (1 / 48) (by norm_num)
  let δ : ℝ := min (ε / 4) (√δ_eq / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_eps : δ ≤ ε / 4 := min_le_left _ _
  have hδ_sq_lt : δ ^ 2 < δ_eq := by
    have h1 : δ ≤ √δ_eq / 2 := min_le_right _ _
    have h2 : δ ^ 2 ≤ (√δ_eq / 2) ^ 2 := pow_le_pow_left₀ hδ.le h1 2
    rw [div_pow, Real.sq_sqrt hδ_eq.le] at h2
    linarith
  -- Indexed centered difference family `B = {p : A × A // ∫ (f p.1 - f p.2)^2 ≤ δ^2}`
  let B := {p : A × A // (∫ z, (f p.1 z - f p.2 z) ^ 2 ∂Q) ≤ δ ^ 2}
  let h : B → E → ℝ := fun p z => (f p.1.1 z - f p.1.2 z) - ∫ w, (f p.1.1 w - f p.1.2 w) ∂Q
  have hMem (c : A) : MemLp (f c) 2 Q :=
    hF2.mono' (mf c).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hdom c z)
  have hInt (p : B) : Integrable (h p) Q :=
    (((hMem p.1.1).integrable one_le_two).sub ((hMem p.1.2).integrable one_le_two)).sub
      (integrable_const _)
  have hZero (p : B) : ∫ z, h p z ∂Q = 0 := by
    have hdiff : Integrable (fun z => f p.1.1 z - f p.1.2 z) Q :=
      ((hMem p.1.1).integrable one_le_two).sub ((hMem p.1.2).integrable one_le_two)
    simp only [h]
    rw [integral_sub hdiff (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hb (p : B) (z : E) : |h p z| ≤ G z := by
    have h1 : |f p.1.1 z - f p.1.2 z| ≤ 2 * F z := by
      calc |f p.1.1 z - f p.1.2 z| ≤ |f p.1.1 z| + |f p.1.2 z| := abs_sub _ _
        _ ≤ F z + F z := add_le_add (hdom p.1.1 z) (hdom p.1.2 z)
        _ = 2 * F z := (two_mul _).symm
    have h2 : |∫ w, (f p.1.1 w - f p.1.2 w) ∂Q| ≤ 2 * ∫ w, F w ∂Q := by
      calc |∫ w, (f p.1.1 w - f p.1.2 w) ∂Q|
          ≤ ∫ w, |f p.1.1 w - f p.1.2 w| ∂Q := abs_integral_le_integral_abs
        _ ≤ ∫ w, 2 * F w ∂Q :=
            integral_mono (((hMem p.1.1).integrable one_le_two).sub
              ((hMem p.1.2).integrable one_le_two)).abs (hFint.const_mul 2) fun w =>
              (abs_sub _ _).trans ((add_le_add (hdom p.1.1 w) (hdom p.1.2 w)).trans
                (two_mul _).symm.le)
        _ = 2 * ∫ w, F w ∂Q := integral_const_mul _ _
    calc |h p z| ≤ |f p.1.1 z - f p.1.2 z| + |∫ w, (f p.1.1 w - f p.1.2 w) ∂Q| := abs_sub _ _
      _ ≤ 2 * F z + 2 * ∫ w, F w ∂Q := add_le_add h1 h2
      _ = G z := by simp [G]; ring
  -- Choose `n₀ ≥ 1` so that for all `m ≥ n₀`, both equicontinuity and `maxEnv / √m` are small
  have hmax_ev := maxEnv_div_sqrt_eventually_lt (ν := Q.prod Q)
    (symEnv_measurable mG) (symEnv_nonneg hG0) (symEnv_memLp hG2)
    (show 0 < η / 12 by positivity)
  obtain ⟨n₀, hn₀_spec⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 1).and (heq_ev.and hmax_ev))
  have hn₀_ge1 : 1 ≤ n₀ := (hn₀_spec n₀ le_rfl).1
  -- For each `m ≥ n₀`, construct the symmetrized majorant `V m` with `∫ V m ≤ η`
  have hV_all (m : ℕ) (hm : n₀ ≤ m) :
      ∃ V : (Fin m → E × E) → ℝ,
        Measurable V ∧ (∀ z, 0 ≤ V z) ∧ Integrable V (prodLaw (Q.prod Q) m) ∧
        (∀ z, ∀ p : B, |(∑ j : Fin m, symGap h p (z j)) / √m| ≤ V z) ∧
        (∫ z, V z ∂(prodLaw (Q.prod Q) m)) ≤ η := by
    have hm1 : 1 ≤ m := hn₀_ge1.trans hm
    let : NeZero m := ⟨by omega⟩
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hrm_pos : 0 < √(m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hspec := hn₀_spec m hm
    -- Ghost symmetrization for outer probability on `(Q × Q)^m`
    let Seq : Set (Fin m → E) :=
      {x | ∃ a b, rhoSq Q f a b < δ_eq ∧
        ε_eq < |(∑ j : Fin m, (f a (x j) - ∫ z, f a z ∂Q)) / √m -
                (∑ j : Fin m, (f b (x j) - ∫ z, f b z ∂Q)) / √m|}
    have hsub_ghost : sumTail h univ ((2 * ε_eq) * √m) ⊆
        (fun x : Fin m → E × E => fun j => (x j).1) ⁻¹' Seq ∪
        (fun x : Fin m → E × E => fun j => (x j).2) ⁻¹' Seq := by
      intro x ⟨p, hp⟩
      have hp' : 2 * ε_eq < |(∑ j : Fin m, h p (x j).1) / √m - (∑ j : Fin m, h p (x j).2) / √m| := by
        rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hrm_pos, lt_div_iff₀ hrm_pos]
        exact hp
      have hrho : rhoSq Q f p.1.1 p.1.2 < δ_eq :=
        (near_bounds mf hdom hF2 hδ.le p.2).1.trans_lt hδ_sq_lt
      have heq_proc (u : Fin m → E) :
          (∑ j : Fin m, h p (u j)) / √m =
            (∑ j : Fin m, (f p.1.1 (u j) - ∫ z, f p.1.1 z ∂Q)) / √m -
            (∑ j : Fin m, (f p.1.2 (u j) - ∫ z, f p.1.2 z ∂Q)) / √m := by
        rw [← sub_div, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [h, integral_sub ((hMem p.1.1).integrable one_le_two)
          ((hMem p.1.2).integrable one_le_two)]
        ring
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      rcases hnot with ⟨h1, h2⟩
      have hn1 : |(∑ j : Fin m, h p (x j).1) / √m| ≤ ε_eq :=
        le_of_not_gt fun hlt => h1 ⟨p.1.1, p.1.2, hrho, by rwa [← heq_proc]⟩
      have hn2 : |(∑ j : Fin m, h p (x j).2) / √m| ≤ ε_eq :=
        le_of_not_gt fun hlt => h2 ⟨p.1.1, p.1.2, hrho, by rwa [← heq_proc]⟩
      linarith [abs_sub ((∑ j : Fin m, h p (x j).1) / √m) ((∑ j : Fin m, h p (x j).2) / √m)]
    have hmpL : MeasurePreserving (fun x : Fin m → E × E => fun j => (x j).1)
        (prodLaw (Q.prod Q) m) (prodLaw Q m) :=
      measurePreserving_pi (fun _ : Fin m => Q.prod Q) (fun _ : Fin m => Q)
        (f := fun _ => Prod.fst) fun _ => measurePreserving_fst
    have hmpR : MeasurePreserving (fun x : Fin m → E × E => fun j => (x j).2)
        (prodLaw (Q.prod Q) m) (prodLaw Q m) :=
      measurePreserving_pi (fun _ : Fin m => Q.prod Q) (fun _ : Fin m => Q)
        (f := fun _ => Prod.snd) fun _ => measurePreserving_snd
    have hpre_le {φ : (Fin m → E × E) → (Fin m → E)}
        (mp : MeasurePreserving φ (prodLaw (Q.prod Q) m) (prodLaw Q m)) :
        (prodLaw (Q.prod Q) m) (φ ⁻¹' Seq) ≤ (prodLaw Q m) Seq := by
      calc (prodLaw (Q.prod Q) m) (φ ⁻¹' Seq)
          ≤ (prodLaw (Q.prod Q) m) (φ ⁻¹' toMeasurable (prodLaw Q m) Seq) :=
            measure_mono (Set.preimage_mono (subset_toMeasurable _ _))
        _ = (prodLaw Q m) (toMeasurable (prodLaw Q m) Seq) :=
            mp.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet
        _ = (prodLaw Q m) Seq := measure_toMeasurable _
    have hrare : (prodLaw (Q.prod Q) m) (sumTail h univ ((2 * ε_eq) * √m)) ≤ (24 : ℝ≥0∞)⁻¹ := by
      have hseq_lt : (prodLaw Q m) Seq < ENNReal.ofReal (1 / 48) := by
        have hlt := hspec.2.1
        change ((prodLaw Q m) Seq).toReal < 1 / 48 at hlt
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hlt
      calc (prodLaw (Q.prod Q) m) (sumTail h univ ((2 * ε_eq) * √m))
          ≤ (prodLaw (Q.prod Q) m) ((fun x : Fin m → E × E => fun j => (x j).1) ⁻¹' Seq) +
              (prodLaw (Q.prod Q) m) ((fun x : Fin m → E × E => fun j => (x j).2) ⁻¹' Seq) :=
            (measure_mono hsub_ghost).trans (measure_union_le _ _)
        _ ≤ (prodLaw Q m) Seq + (prodLaw Q m) Seq := add_le_add (hpre_le hmpL) (hpre_le hmpR)
        _ ≤ ENNReal.ofReal (1 / 48) + ENNReal.ofReal (1 / 48) :=
            add_le_add hseq_lt.le hseq_lt.le
        _ = (24 : ℝ≥0∞)⁻¹ := by
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
            norm_num
            rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
            norm_num
    obtain ⟨V, mV, hV0, hVint, hVmaj, hVmean⟩ :=
      exists_symmetrized_majorant (Q := Q) (n := m) hb mG hG0 hG2 (by positivity : 0 ≤ 2 * ε_eq) hrare
    refine ⟨V, mV, hV0, hVint, hVmaj, hVmean.trans ?_⟩
    have hmax_lt : ∫ x, maxEnv (symEnv G) x / √m ∂(prodLaw (Q.prod Q) m) < η / 12 := hspec.2.2
    unfold ε_eq
    linarith
  -- Choose `n` large enough so the first term of Lemma 2.9.1 is `< ε / 4`
  let K0 : ℝ := (n₀ : ℝ) * (∫ z, G z ∂Q) + 1
  have hK0 : 0 < K0 := add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg hG0)) one_pos
  have hgmax_ev := gaussian_max_div_sqrt_eventually_lt (show 0 < ε / (4 * K0) by positivity)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [eventually_ge_atTop n₀, hgmax_ev] with n hn hgm
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) hn
  have hr_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
  obtain ⟨H_pi, hH_pi_int, hH_pi_ae, hH_pi_mean⟩ :=
    multiplier_majorant_on_prod (Q := Q) hInt hZero hb hG0 hGint hn₀_ge1 hn hη.le
      (fun m hm _ => hV_all m hm)
  -- Add the centering shift `δ * |(∑ i, g i) / √n|` (mean ≤ `δ ≤ ε / 4`)
  let shift : (Fin n → E) × (Fin n → ℝ) → ℝ :=
    fun y => δ * |(∑ i : Fin n, (1 / √n) * y.2 i)|
  have hshift_g_int : Integrable (fun g : Fin n → ℝ => δ * |∑ i : Fin n, (1 / √n) * g i|)
      (stdGaussianPi n) :=
    ((memLp_linear_stdGaussianPi (fun _ : Fin n => 1 / √n) 1).integrable le_rfl).abs.const_mul δ
  have hshift_int : Integrable shift ((prodLaw Q n).prod (stdGaussianPi n)) :=
    (measurePreserving_snd (μ := prodLaw Q n) (ν := stdGaussianPi n)).integrable_comp_of_integrable
      hshift_g_int
  have hshift_mean : ∫ y, shift y ∂((prodLaw Q n).prod (stdGaussianPi n)) ≤ δ := by
    rw [mp_integral_comp (measurePreserving_snd (μ := prodLaw Q n) (ν := stdGaussianPi n))
      hshift_g_int.aestronglyMeasurable, integral_const_mul]
    have hsq_int : Integrable (fun g : Fin n → ℝ => (∑ i : Fin n, (1 / √n) * g i) ^ 2)
        (stdGaussianPi n) :=
      (memLp_linear_stdGaussianPi (fun _ : Fin n => 1 / √n) 2).integrable_sq
    have hsq_val : ∫ g, (∑ i : Fin n, (1 / √n) * g i) ^ 2 ∂(stdGaussianPi n) = 1 := by
      rw [integral_sq_linear_stdGaussianPi]
      simp [one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), hn_pos.ne']
    have habs_le : ∫ g, |∑ i : Fin n, (1 / √n) * g i| ∂(stdGaussianPi n) ≤ 1 := by
      have hdom_g : Integrable (fun g : Fin n → ℝ => ((∑ i : Fin n, (1 / √n) * g i) ^ 2 + 1) / 2)
          (stdGaussianPi n) :=
        (hsq_int.add (integrable_const 1)).div_const 2
      calc ∫ g, |∑ i : Fin n, (1 / √n) * g i| ∂(stdGaussianPi n)
          ≤ ∫ g, ((∑ i : Fin n, (1 / √n) * g i) ^ 2 + 1) / 2 ∂(stdGaussianPi n) :=
            integral_mono ((memLp_linear_stdGaussianPi _ 1).integrable le_rfl).abs hdom_g fun g => by
              nlinarith [sq_nonneg (|∑ i : Fin n, (1 / √n) * g i| - 1),
                sq_abs (∑ i : Fin n, (1 / √n) * g i)]
        _ = (1 + 1) / 2 := by
            rw [integral_div, integral_add hsq_int (integrable_const 1), hsq_val,
              integral_const, probReal_univ, one_smul]
        _ = 1 := by norm_num
    calc δ * ∫ g, |∑ i : Fin n, (1 / √n) * g i| ∂(stdGaussianPi n)
        ≤ δ * 1 := mul_le_mul_of_nonneg_left habs_le hδ.le
      _ = δ := mul_one δ
  let H_tot : (Fin n → E) × (Fin n → ℝ) → ℝ := fun y => H_pi y + shift y
  have hH_tot_int : Integrable H_tot ((prodLaw Q n).prod (stdGaussianPi n)) :=
    hH_pi_int.add hshift_int
  have hH_tot_mean : ∫ y, H_tot y ∂((prodLaw Q n).prod (stdGaussianPi n)) < ε := by
    rw [integral_add hH_pi_int hshift_int]
    have hfirst_lt :
        (n₀ : ℝ) * (∫ z, G z ∂Q) * (∫ g, (⨆ i : Fin n, |g i|) / √n ∂(stdGaussianPi n)) < ε / 4 := by
      have hg_nn : 0 ≤ ∫ g, (⨆ i : Fin n, |g i|) / √n ∂(stdGaussianPi n) := by
        refine integral_nonneg fun g => div_nonneg ?_ hr_pos.le
        exact (abs_nonneg (g ⟨0, hn_pos⟩)).trans
          (le_ciSup (f := fun i : Fin n => |g i|) (Set.finite_range _).bddAbove ⟨0, hn_pos⟩)
      have hK_le : (n₀ : ℝ) * (∫ z, G z ∂Q) ≤ K0 := by simp [K0]
      calc (n₀ : ℝ) * (∫ z, G z ∂Q) * (∫ g, (⨆ i : Fin n, |g i|) / √n ∂(stdGaussianPi n))
          ≤ K0 * (∫ g, (⨆ i : Fin n, |g i|) / √n ∂(stdGaussianPi n)) :=
            mul_le_mul_of_nonneg_right hK_le hg_nn
        _ < K0 * (ε / (4 * K0)) := mul_lt_mul_of_pos_left hgm hK0
        _ = ε / 4 := by field_simp [hK0.ne']
    have hsecond_eq : (1 + √gaussFourthMoment) * η = ε / 4 := by
      change L * (ε / (4 * L)) = ε / 4
      field_simp [hL.ne']
    linarith
  -- Pull `H_tot` back from `(prodLaw Q n).prod (stdGaussianPi n)` to `P.prod (stdGaussian (EuclideanSpace ℝ (Fin n)))`
  let eLp : (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have hmp_g : MeasurePreserving eLp.symm (stdGaussian (EuclideanSpace ℝ (Fin n))) (stdGaussianPi n) :=
    MeasurePreserving.symm eLp ⟨eLp.measurable, GaussianStein.map_stdGaussianPi n⟩
  let Φ : Ω × EuclideanSpace ℝ (Fin n) → (Fin n → E) × (Fin n → ℝ) :=
    Prod.map (sampleRow Z n) eLp.symm
  have hmp_Φ : MeasurePreserving Φ (P.prod (stdGaussian (EuclideanSpace ℝ (Fin n))))
      ((prodLaw Q n).prod (stdGaussianPi n)) :=
    (measurePreserving_sampleRow iid n).prod hmp_g
  refine ⟨H_tot ∘ Φ, hmp_Φ.integrable_comp_of_integrable hH_tot_int, ?_, ?_⟩
  · filter_upwards [hmp_Φ.quasiMeasurePreserving.ae hH_pi_ae] with ⟨ω, g⟩ hω a b hab
    let p : B := ⟨(a, b), hab⟩
    have hinner : ⟪g, WithLp.toLp 2 (fun i : Fin n => f a (Z i ω) / √n) -
        WithLp.toLp 2 (fun i : Fin n => f b (Z i ω) / √n)⟫ =
        (∑ i : Fin n, (eLp.symm g) i * h p (Z i ω)) / √n +
          (∫ w, (f a w - f b w) ∂Q) * (∑ i : Fin n, (1 / √n) * (eLp.symm g) i) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_div, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hgi : (eLp.symm g) i = g i := rfl
      simp only [WithLp.ofLp_sub, Pi.sub_apply, Pi.star_apply, star_trivial,
        hgi, h, p]
      ring
    rw [hinner]
    have hmean_le : |∫ w, (f a w - f b w) ∂Q| ≤ δ := (near_bounds mf hdom hF2 hδ.le hab).2
    calc |(∑ i : Fin n, (eLp.symm g) i * h p (Z i ω)) / √n +
            (∫ w, (f a w - f b w) ∂Q) * (∑ i : Fin n, (1 / √n) * (eLp.symm g) i)|
        ≤ |(∑ i : Fin n, (eLp.symm g) i * h p (Z i ω)) / √n| +
            |(∫ w, (f a w - f b w) ∂Q) * (∑ i : Fin n, (1 / √n) * (eLp.symm g) i)| :=
          abs_add_le _ _
      _ ≤ H_pi (Φ (ω, g)) + δ * |∑ i : Fin n, (1 / √n) * (eLp.symm g) i| := by
          refine add_le_add (hω p) ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right hmean_le (abs_nonneg _)
      _ = (H_tot ∘ Φ) (ω, g) := rfl
  · change (∫ y, H_tot (Φ y) ∂(P.prod (stdGaussian (EuclideanSpace ℝ (Fin n))))) < ε
    rw [mp_integral_comp hmp_Φ hH_tot_int.aestronglyMeasurable]
    exact hH_tot_mean

/-! ## Discharging `ProdEquicont`: canonical product law and explicit `Pointwise` -/

private lemma prodEquicont_of_canonical [IsProbabilityMeasure Q]
    (d : Donsker (Measure.infinitePi fun _ : ℕ => Q) Q (fun i x => x i) f) :
    ProdEquicont Q f := by
  intro ε hε η hη
  obtain ⟨δ, hδ, hev⟩ := d.equicont ε hε η hη
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hev] with n hn
  let S : Set (Fin n → E) :=
    {x | ∃ a b, rhoSq Q f a b < δ ∧
      ε < |(∑ j : Fin n, (f a (x j) - ∫ z, f a z ∂Q)) / √n -
           (∑ j : Fin n, (f b (x j) - ∫ z, f b z ∂Q)) / √n|}
  have heq : (prodLaw Q n).real S =
      (Measure.infinitePi fun _ : ℕ => Q).real ((fun (x : ℕ → E) (j : Fin n) => x j.val) ⁻¹' S) :=
    congrArg ENNReal.toReal (canonical_row_outer_eq (Q := Q) n S).symm
  rw [heq]
  refine (measureReal_mono ?_).trans_lt hn
  rintro x ⟨a, b, hrho, hlt⟩
  exact ⟨a, b, hrho, hlt.le⟩

private lemma prodEquicont_of_pointwise (iid : IID P Q Z) (d : Donsker P Q Z f)
    (hdom : ∀ a z, |f a z| ≤ F z) (hF2 : MemLp F 2 Q) (pw : Pointwise f) :
    ProdEquicont Q f := by
  let : IsProbabilityMeasure P := iid.probability
  let : IsProbabilityMeasure Q := iid.obsProbability
  obtain ⟨mf, seq, hseq⟩ := pw
  have hFint : Integrable F Q := hF2.integrable one_le_two
  have hFsq : Integrable (fun z => F z ^ 2) Q := hF2.integrable_sq
  have hmem (c : A) : MemLp (f c) 2 Q :=
    hF2.mono' (mf c).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hdom c z)
  intro ε hε η hη
  obtain ⟨δ, hδ, hev⟩ := d.equicont ε hε η hη
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hev] with n hn
  let proc (c : A) (x : Fin n → E) : ℝ := (∑ j : Fin n, (f c (x j) - ∫ z, f c z ∂Q)) / √n
  let S : Set (Fin n → E) := {x | ∃ a b, rhoSq Q f a b < δ ∧ ε < |proc a x - proc b x|}
  -- By dominated convergence under the `L²(Q)` envelope `F`, `S` is a countable union of measurable sets
  have hS_eq : S = ⋃ p : ℕ, ⋃ q : ℕ, ⋃ (_ : rhoSq Q f (seq p) (seq q) < δ),
      {x : Fin n → E | ε < |proc (seq p) x - proc (seq q) x|} := by
    apply Set.Subset.antisymm
    · rintro x ⟨a, b, hrho, hlt⟩
      obtain ⟨sa, hsa⟩ := hseq a
      obtain ⟨sb, hsb⟩ := hseq b
      have hint_a : Tendsto (fun k => ∫ z, f (seq (sa k)) z ∂Q) atTop (𝓝 (∫ z, f a z ∂Q)) :=
        tendsto_integral_of_dominated_convergence F (fun k => (mf _).aestronglyMeasurable) hFint
          (fun k => ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hdom _ z)
          (ae_of_all _ hsa)
      have hint_b : Tendsto (fun k => ∫ z, f (seq (sb k)) z ∂Q) atTop (𝓝 (∫ z, f b z ∂Q)) :=
        tendsto_integral_of_dominated_convergence F (fun k => (mf _).aestronglyMeasurable) hFint
          (fun k => ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hdom _ z)
          (ae_of_all _ hsb)
      have hsq_diff : Tendsto (fun k => ∫ z, (f (seq (sa k)) z - f (seq (sb k)) z) ^ 2 ∂Q)
          atTop (𝓝 (∫ z, (f a z - f b z) ^ 2 ∂Q)) :=
        tendsto_integral_of_dominated_convergence (fun z => 4 * F z ^ 2)
          (fun k => (((mf _).sub (mf _)).pow_const 2).aestronglyMeasurable) (hFsq.const_mul 4)
          (fun k => ae_of_all _ fun z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            have h1 : |f (seq (sa k)) z - f (seq (sb k)) z| ≤ 2 * F z :=
              (abs_sub _ _).trans ((add_le_add (hdom _ z) (hdom _ z)).trans
                (two_mul _).symm.le)
            have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
            rw [sq_abs] at h2
            linarith)
          (ae_of_all _ fun z => ((hsa z).sub (hsb z)).pow 2)
      have hrho_lim : Tendsto (fun k => rhoSq Q f (seq (sa k)) (seq (sb k)))
          atTop (𝓝 (rhoSq Q f a b)) := by
        have hvar_eq (u v : A) :
            rhoSq Q f u v = (∫ z, (f u z - f v z) ^ 2 ∂Q) -
              ((∫ z, f u z ∂Q) - (∫ z, f v z ∂Q)) ^ 2 := by
          have hsub : MemLp (fun z => f u z - f v z) 2 Q := (hmem u).sub (hmem v)
          change variance (fun z => f u z - f v z) Q = _
          rw [variance_eq_sub hsub,
            integral_sub ((hmem u).integrable one_le_two) ((hmem v).integrable one_le_two)]
          rfl
        simp_rw [hvar_eq]
        exact hsq_diff.sub ((hint_a.sub hint_b).pow 2)
      have hproc_lim : Tendsto (fun k => |proc (seq (sa k)) x - proc (seq (sb k)) x|)
          atTop (𝓝 |proc a x - proc b x|) := by
        have ha_p : Tendsto (fun k => proc (seq (sa k)) x) atTop (𝓝 (proc a x)) :=
          (tendsto_finsetSum univ fun j _ => (hsa (x j)).sub hint_a).div_const _
        have hb_p : Tendsto (fun k => proc (seq (sb k)) x) atTop (𝓝 (proc b x)) :=
          (tendsto_finsetSum univ fun j _ => (hsb (x j)).sub hint_b).div_const _
        exact (ha_p.sub hb_p).abs
      obtain ⟨k, hkrho, hklt⟩ :=
        ((hrho_lim.eventually (gt_mem_nhds hrho)).and
          (hproc_lim.eventually (lt_mem_nhds hlt))).exists
      exact Set.mem_iUnion.mpr ⟨sa k, Set.mem_iUnion.mpr ⟨sb k, Set.mem_iUnion.mpr ⟨hkrho, hklt⟩⟩⟩
    · refine Set.iUnion_subset fun p => Set.iUnion_subset fun q => Set.iUnion_subset fun hrho => ?_
      intro x hx
      exact ⟨seq p, seq q, hrho, hx⟩
  have mS : MeasurableSet S := by
    rw [hS_eq]
    refine MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q =>
      MeasurableSet.iUnion fun _ => measurableSet_lt measurable_const ?_
    have mproc (c : A) : Measurable (proc c) :=
      (Finset.measurable_fun_sum univ fun j _ =>
        ((mf c).comp (measurable_pi_apply j)).sub measurable_const).div_const _
    exact ((mproc (seq p)).sub (mproc (seq q))).abs
  have mp := measurePreserving_sampleRow iid n
  have heq : (prodLaw Q n).real S = P.real (sampleRow Z n ⁻¹' S) :=
    congrArg ENNReal.toReal (mp.measure_preimage mS.nullMeasurableSet).symm
  rw [heq]
  refine (measureReal_mono ?_).trans_lt hn
  rintro ω ⟨a, b, hrho, hlt⟩
  exact ⟨a, b, hrho, hlt.le⟩

/-! ## Public multiplier bridge theorems -/

/-- The Gaussian multiplier bound (van der Vaart and Wellner 1996, Corollary 2.9.4 and
Lemma 2.3.11) proved under the source product-coordinate Donsker hypothesis on `Q^ℕ`
and pulled back along any `IID P Q Z` sample. No `Pointwise` hypothesis is needed. -/
theorem gaussianMultiplier_of_canonical (iid : IID P Q Z)
    (d : Donsker (Measure.infinitePi fun _ : ℕ => Q) Q (fun i x => x i) f)
    (mf : ∀ a, Measurable (f a)) (mF : Measurable F)
    (hdom : ∀ a z, |f a z| ≤ F z) (hF2 : MemLp F 2 Q) :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∃ H : Ω × EuclideanSpace ℝ (Fin n) → ℝ,
        Integrable H (P.prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) ∧
        (∀ᵐ y ∂(P.prod (stdGaussian (EuclideanSpace ℝ (Fin n)))),
          ∀ a b, (∫ z, (f a z - f b z) ^ 2 ∂Q) ≤ δ ^ 2 →
            |⟪y.2, WithLp.toLp 2 (fun i : Fin n => f a (Z i y.1) / √n) -
                   WithLp.toLp 2 (fun i : Fin n => f b (Z i y.1) / √n)⟫| ≤ H y) ∧
        (∫ y, H y ∂(P.prod (stdGaussian (EuclideanSpace ℝ (Fin n))))) < ε := by
  let : IsProbabilityMeasure Q := iid.obsProbability
  exact multiplier_of_prodEquicont iid mf mF hdom hF2 (prodEquicont_of_canonical d)

/-- The Gaussian multiplier bound on an arbitrary `IID P Q Z` sample space when
pointwise measurability (`DonskerEmpiricalProcess.Pointwise f`) is assumed explicitly. -/
theorem gaussianMultiplier_of_pointwise (iid : IID P Q Z) (d : Donsker P Q Z f)
    (mf : ∀ a, Measurable (f a)) (mF : Measurable F)
    (hdom : ∀ a z, |f a z| ≤ F z) (hF2 : MemLp F 2 Q) (pw : Pointwise f) :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∃ H : Ω × EuclideanSpace ℝ (Fin n) → ℝ,
        Integrable H (P.prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) ∧
        (∀ᵐ y ∂(P.prod (stdGaussian (EuclideanSpace ℝ (Fin n)))),
          ∀ a b, (∫ z, (f a z - f b z) ^ 2 ∂Q) ≤ δ ^ 2 →
            |⟪y.2, WithLp.toLp 2 (fun i : Fin n => f a (Z i y.1) / √n) -
                   WithLp.toLp 2 (fun i : Fin n => f b (Z i y.1) / √n)⟫| ≤ H y) ∧
        (∫ y, H y ∂(P.prod (stdGaussian (EuclideanSpace ℝ (Fin n))))) < ε :=
  multiplier_of_prodEquicont iid mf mF hdom hF2 (prodEquicont_of_pointwise iid d hdom hF2 pw)

end SomeBounds.Discrepancy.DonskerColoring
