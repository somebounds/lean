import SomeBounds.Decoupling.ScalarTangent.UniformScalar

/-!
# One-call scalar tangent decoupling without manual rectangle hypotheses

Bridges the canonical decoupled tangent construction `Tangent.construct` (Item 24)
directly to `Products.Rectangles` and the universal `L^p` / controlled-growth
comparisons of Hitczenko and Montgomery-Smith (Theorem 1.1, Item 28).
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Finset Real unitInterval
open scoped ENNReal

namespace SomeBounds.Decoupling.Tangent
open Products

/-- Any sequence of one-step uniform draws `F` for an adapted process `d` satisfies
`Products.Rectangles` on the product extension `(Ω × Seeds, P.prod uniforms)`. -/
theorem rectangles {Ω E : Type*} {m : MeasurableSpace Ω} [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m}
    {d : ℕ → Ω → E} {F : ℕ → Ω → I → E}
    (h : ∀ i, Draw P (ℱ i) (d i) (F i)) (hd : ∀ i, Measurable[ℱ (i + 1)] (d i)) :
    Rectangles (P.prod uniforms) (enlarged ℱ) (original d) (copy F) (prob F) where
  md := original_meas hd
  my i := (draw_meas (h i)).mono ((enlarged ℱ).le _) le_rfl
  known i _ hs := prob_meas h i hs
  law i _ hs _ ht := original_law h hd i hs ht
  joint n s hs := by
    let s' : ℕ → Set E := fun k => if hk : k < n then s ⟨k, hk⟩ else Set.univ
    have hs' : ∀ k ∈ Finset.range n, MeasurableSet (s' k) := fun k hk => by
      have hk' : k < n := Finset.mem_range.mp hk
      simpa [s', hk'] using hs ⟨k, hk'⟩
    have hc := conditional_product h (Finset.range n) hs' (t := Set.univ) MeasurableSet.univ
    rw [Measure.restrict_univ, Set.univ_inter] at hc
    have hset : (⋂ k ∈ Finset.range n, copy F k ⁻¹' s' k) = ⋂ i : Fin n, copy F i.val ⁻¹' s i := by
      ext z
      simp only [Set.mem_iInter, Finset.mem_range, Set.mem_preimage]
      exact ⟨fun hz i => by simpa [s', i.isLt] using hz i.val i.isLt,
        fun hz k hk => by simpa [s', hk] using hz ⟨k, hk⟩⟩
    have hprod (z : Ω × Seeds) :
        (∏ k ∈ Finset.range n, prob F k (s' k) z) = ∏ i : Fin n, prob F i.val (s i) z := by
      rw [← Fin.prod_univ_eq_prod_range (fun k => prob F k (s' k) z) n]
      exact Finset.prod_congr rfl fun i _ => by simp [s', i.isLt]
    rw [← hset, ← hc]
    exact lintegral_congr hprod

end SomeBounds.Decoupling.Tangent

namespace SomeBounds.Decoupling.Travel
open Tangent Products SmallTail TangentGrowth

variable {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℕ m}
  {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private lemma cost_original_eq {d : ℕ → Ω → ℝ} (hd : ∀ i, Measurable[ℱ (i + 1)] (d i))
    {Φ : ℝ → ℝ} (hm : MonotoneOn Φ (Ici 0)) (n : ℕ) :
    cost (P.prod uniforms) Φ (last (original d) n) = cost P Φ (last d n) := by
  let Ψ (x : ℝ) := Φ (max x 0)
  have mm : Monotone Ψ := fun x y hxy =>
    hm (mem_Ici.mpr (le_max_right x 0)) (mem_Ici.mpr (le_max_right y 0)) (max_le_max hxy le_rfl)
  have hmeas : Measurable (last d n) :=
    (Finset.measurable_fun_sum _ fun i _ => (hd i).mono (ℱ.le _) le_rfl).abs
  have hcomp : last (original d) n = (last d n) ∘ Prod.fst := by
    ext z; rfl
  have hn (x : ℝ) : max |x| 0 = |x| := max_eq_left (abs_nonneg x)
  have heq : cost P Ψ (last d n) = cost P Φ (last d n) := by
    simp only [cost, Ψ, last, hn]
  have heq' : cost (P.prod uniforms) Ψ (last (original d) n) =
      cost (P.prod uniforms) Φ (last (original d) n) := by
    simp only [cost, Ψ, last, hn]
  rw [← heq', ← heq, hcomp]
  exact pull_cost measurePreserving_fst hmeas mm.measurable

/-- Universal `L^p` (`p ≥ 1`) comparison for any adapted real process `d` against its
constructed decoupled tangent sequence `copy F`, with the LHS evaluated directly on `P`. -/
theorem constructed_uniform_moment {d : ℕ → Ω → ℝ} {F : ℕ → Ω → I → ℝ}
    (h : ∀ i, Draw P (ℱ i) (d i) (F i)) (hd : ∀ i, Measurable[ℱ (i + 1)] (d i))
    (n : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun ω => ∑ i ∈ Finset.range n, d i ω) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal universal *
        eLpNorm (fun z => ∑ i ∈ Finset.range n, copy F i z) (ENNReal.ofReal p)
          (P.prod uniforms) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hmono : MonotoneOn (fun x : ℝ => x ^ p) (Ici 0) :=
    fun _ hx _ _ hxy => Real.rpow_le_rpow hx hxy hp0.le
  have hmain := uniform_moment (Tangent.rectangles h hd) n hp
  have hpull : eLpNorm (path (original d) n) (ENNReal.ofReal p) (P.prod uniforms) =
      eLpNorm (path d n) (ENNReal.ofReal p) P := by
    rw [moment_repr (fun i => (original_meas hd i).mono ((enlarged ℱ).le _) le_rfl) _ n hp0,
      moment_repr (fun i => (hd i).mono (ℱ.le _) le_rfl) P n hp0,
      cost_original_eq hd hmono n]
  change eLpNorm (path d n) (ENNReal.ofReal p) P ≤
    ENNReal.ofReal universal * eLpNorm (path (copy F) n) (ENNReal.ofReal p) (P.prod uniforms)
  rwa [← hpull]

/-- Controlled-growth loss comparison for any adapted real process `d` against its
constructed decoupled tangent sequence `copy F`, with the LHS evaluated directly on `P`. -/
theorem constructed_controlled {d : ℕ → Ω → ℝ} {F : ℕ → Ω → I → ℝ}
    (h : ∀ i, Draw P (ℱ i) (d i) (F i)) (hd : ∀ i, Measurable[ℱ (i + 1)] (d i))
    (n : ℕ) {q : ℝ} {Φ : ℝ → ℝ} (hq : 0 ≤ q)
    (hm : MonotoneOn Φ (Ici 0)) (hz : Φ 0 = 0)
    (hg : ∀ c ≥ (2 : ℝ), ∀ u, 0 ≤ u → Φ (c * u) ≤ c ^ q * Φ u) :
    (∫⁻ ω, ENNReal.ofReal (Φ |∑ i ∈ Finset.range n, d i ω|) ∂P) ≤
      ENNReal.ofReal (33 * (44 : ℝ) ^ q * exp (3 * max 1 q)) *
        (∫⁻ z, ENNReal.ofReal (Φ |∑ i ∈ Finset.range n, copy F i z|) ∂(P.prod uniforms)) := by
  have hmain := controlled (Tangent.rectangles h hd) n hq hm hz hg
  rw [cost_original_eq hd hm n] at hmain
  simpa only [cost, last, path] using hmain

/-- One-call scalar tangent decoupling (Hitczenko–Montgomery-Smith Theorem 1.1):
from any adapted real sequence `(d_i)` alone (no manual `Rectangles` or conditional-law
kernel needed), there exists a decoupled tangent copy `copy F` on `(Ω × Seeds, P.prod uniforms)`
satisfying simultaneously the tangency/conditional-independence law, the universal `L^p`
bound (`p ≥ 1`), and the general controlled-growth loss bound for all finite horizons `n`. -/
theorem exists_tangent_scalar_decoupling {d : ℕ → Ω → ℝ}
    (hd : ∀ i, Measurable[ℱ (i + 1)] (d i)) :
    ∃ F : ℕ → Ω → I → ℝ,
      (∀ i, Draw P (ℱ i) (d i) (F i)) ∧
      (∀ n (p : ℝ), 1 ≤ p →
        eLpNorm (fun ω => ∑ i ∈ Finset.range n, d i ω) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal universal *
            eLpNorm (fun z => ∑ i ∈ Finset.range n, copy F i z) (ENNReal.ofReal p)
              (P.prod uniforms)) ∧
      (∀ n (q : ℝ) (Φ : ℝ → ℝ), 0 ≤ q → MonotoneOn Φ (Ici 0) → Φ 0 = 0 →
        (∀ c ≥ (2 : ℝ), ∀ u, 0 ≤ u → Φ (c * u) ≤ c ^ q * Φ u) →
        (∫⁻ ω, ENNReal.ofReal (Φ |∑ i ∈ Finset.range n, d i ω|) ∂P) ≤
          ENNReal.ofReal (33 * (44 : ℝ) ^ q * exp (3 * max 1 q)) *
            (∫⁻ z, ENNReal.ofReal (Φ |∑ i ∈ Finset.range n, copy F i z|)
              ∂(P.prod uniforms))) := by
  obtain ⟨F, hF, _, _⟩ := Tangent.construct (P := P) hd
  exact ⟨F, hF, fun n _ hp => constructed_uniform_moment hF hd n hp,
    fun n _ _ hq hm hz hg => constructed_controlled hF hd n hq hm hz hg⟩

/-- One-call universal `L^p` (`p ≥ 1`) scalar tangent decoupling for any adapted real
sequence `(d_i)`, requiring only measurability with respect to the filtration `ℱ`. -/
theorem exists_tangent_uniform_moment {d : ℕ → Ω → ℝ}
    (hd : ∀ i, Measurable[ℱ (i + 1)] (d i)) :
    ∃ F : ℕ → Ω → I → ℝ,
      (∀ i, Draw P (ℱ i) (d i) (F i)) ∧
      ∀ n (p : ℝ), 1 ≤ p →
        eLpNorm (fun ω => ∑ i ∈ Finset.range n, d i ω) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal universal *
            eLpNorm (fun z => ∑ i ∈ Finset.range n, copy F i z) (ENNReal.ofReal p)
              (P.prod uniforms) := by
  obtain ⟨F, hF, hm, _⟩ := exists_tangent_scalar_decoupling (P := P) hd
  exact ⟨F, hF, hm⟩

end SomeBounds.Decoupling.Travel
end
