import SomeBounds.Discrepancy.DonskerWeightedMean
import SomeBounds.Discrepancy.LSVRounding

/-!
# Binary selectors with a different bound for each row

If every selector fails, pick one violated row per selector. Divide this
row by a number strictly between its assigned bound and the violation.
There are only finitely many such witnesses. The digit argument for
that matrix gives one selector contradicting its own witness.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset Real
open scoped Classical ENNReal
open DonskerEmpiricalProcess (IID Donsker)
open MendelsonPartialColoring.Links
namespace SomeBounds.Discrepancy.DonskerColoring
variable {A : Type*} {n : ℕ} {x : A → Vec n} {H : ℝ}

def errorSum (I : Finset (Fin n)) (b : Fin n → Bool) (q : Fin n → ℝ) (z : Vec n) :=
  ∑ i ∈ I, ((if b i then (1:ℝ) else 0) - q i) * z i

/-- Rowwise hereditary bounds, including zero bounds, pass unchanged
to binary rounding for arbitrary (possibly infinite) families. -/
theorem row_rounding (I : Finset (Fin n)) (x : A → Vec n) (d : A → ℝ)
    (h : ∀ J ⊆ I, ∃ e, ∀ a, |signed J e (x a)| ≤ d a)
    (q : Fin n → ℝ) (hq : ∀ i ∈ I, q i ∈ Set.Icc 0 1) :
    ∃ b, ∀ a, |errorSum I b q (x a)| ≤ d a := by
  by_contra! fail
  choose a ha using fail
  choose m hm hm' using fun b => exists_between (ha b)
  obtain ⟨_,h₀⟩ := h ∅ (empty_subset _)
  have hp (b) : 0 < m b := (abs_nonneg _).trans_lt ((h₀ (a b)).trans_lt (hm b))
  let y (b : Fin n → Bool) (i : Fin n) := x (a b) i / m b
  have hered (J : Finset (Fin n)) (hJ : J ⊆ I) :
      ∃ e : Fin n → Bool, ∀ z ∈ Set.range y,
        |∑ i ∈ J, (if e i then (1:ℝ) else -1) * z i| ≤ 1 := by
    obtain ⟨e,he⟩ := h J hJ
    refine ⟨e,?_⟩
    rintro _ ⟨b,rfl⟩
    simp only [y,← mul_div_assoc,← sum_div,abs_div,abs_of_pos (hp b),div_le_one (hp b)]
    exact (he (a b)).trans (hm b).le
  obtain ⟨z,hz,good⟩ := LSVRounding.lsvIntegerMatrix I (Set.range y) (Set.finite_range y) 1 hered q
  let b i := decide (z i = 1)
  have eq (i : Fin n) (hi : i ∈ I) : (z i:ℝ) = if b i then 1 else 0 := by
    have close := abs_lt.mp (hz i hi)
    have lo : (-1:ℝ) < z i := by linarith [(hq i hi).1]
    have up : (z i:ℝ) < 2 := by linarith [(hq i hi).2]
    have lo' : (-1:ℤ) < z i := by exact_mod_cast lo
    have up' : z i < 2 := by exact_mod_cast up
    rcases (show z i = 0 ∨ z i = 1 by omega) with hh | hh <;> simp [b,hh]
  have heq : ∑ i ∈ I, ((z i:ℝ)-q i)*y b i = errorSum I b q (x (a b)) / m b := by
    unfold errorSum
    rw [sum_div]
    exact sum_congr rfl fun i hi => by rw [eq i hi]; exact (mul_div_assoc _ _ _).symm
  have hb := good (y b) (Set.mem_range_self _)
  rw [heq,abs_div,abs_of_pos (hp b),div_le_one (hp b)] at hb
  exact (hm' b).not_ge hb

def SelectorsAt (x : A → Vec n) (H : ℝ) : Prop :=
  ∀ I : Finset (Fin n), ∀ α u, Allowed α u →
    ∀ q : Fin n → ℝ, (∀ i ∈ I, q i ∈ Set.Icc 0 1) →
      ∃ b : Fin n → Bool,
        (∀ a, |errorSum I b q (scaleRows α x a)| ≤ H) ∧
        ∀ k, |errorSum I b q (u k)| ≤ 5

theorem BalancedAt.round (h : BalancedAt x H) : SelectorsAt x H := by
  intro I α u hu q hq
  let row : A ⊕ Bool → Vec n := Sum.elim (scaleRows α x) u
  let d : A ⊕ Bool → ℝ := Sum.elim (fun _ => H) (fun _ => 5)
  have he (J : Finset (Fin n)) (_ : J ⊆ I) : ∃ e, ∀ a, |signed J e (row a)| ≤ d a := by
    obtain ⟨e,he,hk⟩ := h J α u hu
    exact ⟨e,fun a => by cases a with
      | inl i => exact he i
      | inr k => exact hk k⟩
  obtain ⟨b,hb⟩ := row_rounding I row d he q hq
  exact ⟨b,fun a => hb (.inl a),fun k => hb (.inr k)⟩

theorem binary_finite {B : Vec n} (hB : ∀ a i, |x a i| ≤ B i) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1) {s : ℕ}
    (hn : (cap (s+2):ℝ) ≤ (1/1048576) * ρ * n) (t : ℕ) :
    SelectorsAt x (budget n ρ ‖B‖ (gamma x s) (w t * small B ρ) (gamma x t)) :=
  BalancedAt.round (weighted_finite hB hρ hρ' hn t)

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
variable {P : Measure Ω} {Q : Measure E} {Z : ℕ → Ω → E} {f : A → E → ℝ} {F : E → ℝ}

theorem binary_hereditary (iid : IID P Q Z) (d : Donsker P Q Z f)
    (env : Envelope Q f F) (mult : GaussianMultiplierRule P Q Z f F) :
    ∀ ε > (0:ℝ), Tendsto (fun n => P.real
      {ω | ¬ SelectorsAt (sample Z f n ω) ε}) atTop (𝓝 0) := by
  let : IsProbabilityMeasure P := iid.probability
  intro ε he
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_)
    (weighted_hereditary iid d env mult ε he)
  exact measureReal_mono (fun _ hfail h => hfail (BalancedAt.round h))

/-- One binary selector controls the discrepancy on the original function
scale and the two unscaled auxiliary sums. The result is uniform in q. -/
theorem binary_raw (iid : IID P Q Z) (d : Donsker P Q Z f)
    (env : Envelope Q f F) (mult : GaussianMultiplierRule P Q Z f F) :
    ∀ ε > (0:ℝ), Tendsto (fun n => P.real
      {ω | ¬ ∀ I : Finset (Fin n), ∀ α u, Allowed α u →
        ∀ q : Fin n → ℝ, (∀ i ∈ I, q i ∈ Set.Icc 0 1) →
          ∃ b : Fin n → Bool,
            (∀ a, |∑ i ∈ I, ((if b i then (1:ℝ) else 0) - q i) * (α i * f a (Z i ω))|
               ≤ ε * √n) ∧
            ∀ k, |errorSum I b q (u k)| ≤ 5}) atTop (𝓝 0) := by
  intro ε he
  refine (binary_hereditary iid d env mult ε he).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < √(n:ℝ) := by positivity
  simp only [SelectorsAt,errorSum,scaleRows,scaleRow,sample,project,WithLp.ofLp_toLp,
    ← mul_div_assoc,← sum_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]

/-! ## Discharged multiplier versions (canonical product law and explicit `Pointwise`) -/

theorem binary_hereditary_of_canonical (iid : IID P Q Z)
    (d : Donsker (Measure.infinitePi fun _ : ℕ => Q) Q (fun i x => x i) f)
    (env : Envelope Q f F) :
    ∀ ε > (0:ℝ), Tendsto (fun n => P.real
      {ω | ¬ SelectorsAt (sample Z f n ω) ε}) atTop (𝓝 0) :=
  binary_hereditary iid (donsker_of_canonical iid d) env
    (fun _ _ _ => gaussianMultiplierRule_of_canonical_witness iid d env)

theorem binary_raw_of_canonical (iid : IID P Q Z)
    (d : Donsker (Measure.infinitePi fun _ : ℕ => Q) Q (fun i x => x i) f)
    (env : Envelope Q f F) :
    ∀ ε > (0:ℝ), Tendsto (fun n => P.real
      {ω | ¬ ∀ I : Finset (Fin n), ∀ α u, Allowed α u →
        ∀ q : Fin n → ℝ, (∀ i ∈ I, q i ∈ Set.Icc 0 1) →
          ∃ b : Fin n → Bool,
            (∀ a, |∑ i ∈ I, ((if b i then (1:ℝ) else 0) - q i) * (α i * f a (Z i ω))|
               ≤ ε * √n) ∧
            ∀ k, |errorSum I b q (u k)| ≤ 5}) atTop (𝓝 0) :=
  binary_raw iid (donsker_of_canonical iid d) env
    (fun _ _ _ => gaussianMultiplierRule_of_canonical_witness iid d env)

theorem binary_hereditary_canonical [IsProbabilityMeasure Q]
    (d : Donsker (Measure.infinitePi fun _ : ℕ => Q) Q (fun i x => x i) f)
    (env : Envelope Q f F) :
    ∀ ε > (0:ℝ), Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => Q).real
      {x | ¬ SelectorsAt (sample (fun i x => x i) f n x) ε}) atTop (𝓝 0) :=
  binary_hereditary_of_canonical canonicalIID d env

theorem binary_raw_canonical [IsProbabilityMeasure Q]
    (d : Donsker (Measure.infinitePi fun _ : ℕ => Q) Q (fun i x => x i) f)
    (env : Envelope Q f F) :
    ∀ ε > (0:ℝ), Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => Q).real
      {x | ¬ ∀ I : Finset (Fin n), ∀ α u, Allowed α u →
        ∀ q : Fin n → ℝ, (∀ i ∈ I, q i ∈ Set.Icc 0 1) →
          ∃ b : Fin n → Bool,
            (∀ a, |∑ i ∈ I, ((if b i then (1:ℝ) else 0) - q i) * (α i * f a (x i))|
               ≤ ε * √n) ∧
            ∀ k, |errorSum I b q (u k)| ≤ 5}) atTop (𝓝 0) := by
  intro ε hε
  simpa only [] using binary_raw_of_canonical canonicalIID d env ε hε

theorem binary_hereditary_of_pointwise (iid : IID P Q Z) (d : Donsker P Q Z f)
    (env : Envelope Q f F) (pw : DonskerEmpiricalProcess.Pointwise f) :
    ∀ ε > (0:ℝ), Tendsto (fun n => P.real
      {ω | ¬ SelectorsAt (sample Z f n ω) ε}) atTop (𝓝 0) :=
  binary_hereditary iid d env (gaussianMultiplierRule_of_pointwise pw)

theorem binary_raw_of_pointwise (iid : IID P Q Z) (d : Donsker P Q Z f)
    (env : Envelope Q f F) (pw : DonskerEmpiricalProcess.Pointwise f) :
    ∀ ε > (0:ℝ), Tendsto (fun n => P.real
      {ω | ¬ ∀ I : Finset (Fin n), ∀ α u, Allowed α u →
        ∀ q : Fin n → ℝ, (∀ i ∈ I, q i ∈ Set.Icc 0 1) →
          ∃ b : Fin n → Bool,
            (∀ a, |∑ i ∈ I, ((if b i then (1:ℝ) else 0) - q i) * (α i * f a (Z i ω))|
               ≤ ε * √n) ∧
            ∀ k, |errorSum I b q (u k)| ≤ 5}) atTop (𝓝 0) :=
  binary_raw iid d env (gaussianMultiplierRule_of_pointwise pw)

end SomeBounds.Discrepancy.DonskerColoring
