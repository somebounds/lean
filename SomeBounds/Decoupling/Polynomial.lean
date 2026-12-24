module

public import SomeBounds.Decoupling.ConvexDecoupling

/-!
# Decoupling terms of different degrees

For mixed degrees, assign each monomial of degree k to k distinct copies
uniformly among the m copies. This is the convention of Giné, Corollary 2.3,
in *Lectures on Probability Theory and Statistics* (Saint-Flour, 1996), p. 7.
The proofs below reduce both comparisons to the common order m.
-/
open MeasureTheory Finset
open scoped Classical ENNReal
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.Polynomial

variable {I S E : Type*} [Fintype I] {m k : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Ratio of the number of shorter tuples to the number of longer tuples. -/
def ratio (I : Type*) [Fintype I] (k m : ℕ) : ℝ :=
  Fintype.card (Fin k ↪ I) / (Fintype.card (Fin m ↪ I) : ℝ)

private def multiplicity (r : Fin k ↪ Fin m) (i : Fin k ↪ I) : ℝ :=
  ∑ v : Fin m ↪ I, if r.trans v = i then (1 : ℝ) else 0

private lemma equal_counts (r : Fin k ↪ Fin m) (i j : Fin k ↪ I) :
    multiplicity r i = multiplicity r j := by
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair i j i.injective j.injective
  unfold multiplicity
  let e := (Equiv.refl (Fin m)).embeddingCongr p
  refine Fintype.sum_equiv e _ _ fun v => ?_
  have he : r.trans (e v) = j ↔ r.trans v = i := by
    constructor
    · intro h
      ext l
      exact p.injective ((DFunLike.congr_fun h l).trans (hp l).symm)
    · intro h
      ext l
      exact (congrArg p (DFunLike.congr_fun h l)).trans (hp l)
  simp only [he]

private lemma count (hn : m ≤ Fintype.card I) (r : Fin k ↪ Fin m) (i : Fin k ↪ I) :
    ratio I k m * multiplicity r i = 1 := by
  have h : (Fintype.card (Fin m ↪ I) : ℝ) ≠ 0 := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin]
    exact_mod_cast (Nat.descFactorial_pos.mpr hn).ne'
  have he : (Fintype.card (Fin k ↪ I) : ℝ) * multiplicity r i =
      Fintype.card (Fin m ↪ I) := by
    calc
      _ = ∑ j : Fin k ↪ I, multiplicity r j := by
        simp_rw [fun j => equal_counts r j i, sum_const, card_univ, nsmul_eq_mul]
      _ = _ := by unfold multiplicity; rw [sum_comm]; simp
  rw [ratio, div_mul_eq_mul_div, he, div_self h]

/-- Restricting a uniform ordered m-tuple to prescribed positions gives
a uniform ordered k-tuple. -/
theorem restrictSum (hn : m ≤ Fintype.card I) (r : Fin k ↪ Fin m)
    (F : (Fin k ↪ I) → E) :
    ratio I k m • (∑ v : Fin m ↪ I, F (r.trans v)) = ∑ i, F i := by
  have h : (∑ v : Fin m ↪ I, F (r.trans v)) = ∑ i, multiplicity r i • F i := by
    unfold multiplicity
    simp only [sum_smul]
    rw [sum_comm (γ := Fin k ↪ I)]
    simp [ite_smul]
  rw [h, smul_sum]
  simp only [smul_smul, count hn, one_smul]

/-- A degree k term uses each injection of its k slots into the m copies
with weight (m-k)!/m!. -/
def copyWeight (k m : ℕ) : ℝ := (Fintype.card (Fin k ↪ Fin m) : ℝ)⁻¹

theorem copyWeight_eq (hk : k ≤ m) :
    copyWeight k m = ((m-k).factorial : ℝ) / m.factorial := by
  have he : ((m-k).factorial : ℝ) * (m.descFactorial k : ℝ) = m.factorial :=
    by exact_mod_cast Nat.factorial_mul_descFactorial hk
  have hn : 0 < (m.descFactorial k : ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr hk
  have hf : 0 < ((m-k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [copyWeight, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, ← he]
  field_simp

def raise (m : ℕ) (f : (Fin k ↪ I) → (Fin k → S) → E)
    (v : Fin m ↪ I) (x : Fin m → S) :=
  copyWeight k m • ∑ r : Fin k ↪ Fin m, ratio I k m • f (r.trans v) (x ∘ r)

omit [NormedSpace ℝ E] in
private lemma reindexCopies (p : Equiv.Perm (Fin m)) (F : (Fin k ↪ Fin m) → E) :
    (∑ r : Fin k ↪ Fin m, F (r.trans p.toEmbedding)) = ∑ r, F r :=
  Fintype.sum_equiv ((Equiv.refl (Fin k)).embeddingCongr p) _ _ (fun _ => rfl)

theorem raise_symmetric (f : (Fin k ↪ I) → (Fin k → S) → E) :
    SimultaneousSymmetry (raise m f) := by
  intro i x p
  unfold raise
  exact congrArg (copyWeight k m • ·)
    (reindexCopies p fun r => ratio I k m • f (r.trans i) (x ∘ r))

theorem coupled_raise (hn : m ≤ Fintype.card I) (hk : k ≤ m)
    (f : (Fin k ↪ I) → (Fin k → S) → E) (x : I → S) :
    coupled (raise m f) x = coupled f x := by
  let F (i : Fin k ↪ I) := f i (x ∘ i)
  change (∑ v : Fin m ↪ I, copyWeight k m • ∑ r : Fin k ↪ Fin m, ratio I k m • F (r.trans v)) = ∑ i, F i
  rw [← smul_sum, sum_comm]
  have he (r : Fin k ↪ Fin m) : (∑ v : Fin m ↪ I, ratio I k m • F (r.trans v)) = ∑ i, F i := by
    rw [← smul_sum, restrictSum hn]
  simp only [he, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, copyWeight]
  apply inv_smul_smul₀
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'

def distinctCopies (m : ℕ) (f : (Fin k ↪ I) → (Fin k → S) → E) (y : I → Fin m → S) :=
  copyWeight k m • ∑ i, ∑ r : Fin k ↪ Fin m, f i (fun j => y (i j) (r j))

theorem decoupled_raise (hn : m ≤ Fintype.card I)
    (f : (Fin k ↪ I) → (Fin k → S) → E) (y : I → Fin m → S) :
    decoupled (raise m f) y = distinctCopies m f y := by
  let F (r : Fin k ↪ Fin m) (i : Fin k ↪ I) := f i (fun j => y (i j) (r j))
  change (∑ v : Fin m ↪ I, copyWeight k m • ∑ r : Fin k ↪ Fin m, ratio I k m • F r (r.trans v)) =
    copyWeight k m • ∑ i, ∑ r, F r i
  rw [← smul_sum, sum_comm, sum_comm (γ := Fin k ↪ I)]
  refine congrArg (copyWeight k m • ·) (sum_congr rfl fun r _ => ?_)
  rw [← smul_sum, restrictSum hn]

abbrev Family (I S E : Type*) (m : ℕ) :=
  (k : Fin (m+1)) → (Fin k.val ↪ I) → (Fin k.val → S) → E

def combine (f : Family I S E m) (i : Fin m ↪ I) (x : Fin m → S) :=
  ∑ k, raise m (f k) i x

theorem combine_symmetric (f : Family I S E m) : SimultaneousSymmetry (combine f) :=
  fun i x p => sum_congr rfl fun k _ => raise_symmetric (f k) i x p

theorem coupled_combine (hn : m ≤ Fintype.card I) (f : Family I S E m) (x : I → S) :
    coupled (combine f) x = ∑ k, coupled (f k) x := by
  unfold coupled orderedSum combine
  rw [sum_comm]
  exact sum_congr rfl fun k _ => coupled_raise hn (Nat.le_of_lt_succ k.isLt) (f k) x

theorem decoupled_combine (hn : m ≤ Fintype.card I) (f : Family I S E m) (y : I → Fin m → S) :
    decoupled (combine f) y = ∑ k, distinctCopies m (f k) y := by
  unfold decoupled orderedSum combine
  rw [sum_comm]
  exact sum_congr rfl fun k _ => decoupled_raise hn (f k) y

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem measurable_combine [MeasurableSpace S] (f : Family I S E m)
    (hf : ∀ k i, Measurable (f k i)) (i : Fin m ↪ I) : Measurable (combine f i) := by
  unfold combine raise
  refine Finset.measurable_fun_sum _ fun k _ => measurable_const.smul ?_
  refine Finset.measurable_fun_sum _ fun r _ => measurable_const.smul ?_
  exact (hf k _).comp (Measurable.of_eval fun j => measurable_pi_apply (r j))

/-- The coefficient depends on the ordered observation labels. -/
def form (a : (Fin k ↪ I) → E) (i : Fin k ↪ I) (x : Fin k → ℝ) :=
  (∏ j, x j) • a i

omit [Fintype I] [SecondCountableTopology E] in
lemma form_measurable (a : (Fin k ↪ I) → E) (i : Fin k ↪ I) : Measurable (form a i) := by
  exact (Finset.measurable_fun_prod _ fun j _ => measurable_pi_apply j).smul_const _

omit [Fintype I] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma form_symmetric (a : (Fin k ↪ I) → E)
    (ha : ∀ i (p : Equiv.Perm (Fin k)), a (p.toEmbedding.trans i) = a i) :
    SimultaneousSymmetry (form a) := by
  intro i x p
  unfold form
  rw [ha]
  exact congrArg (· • a i) (Equiv.prod_comp p x)

abbrev Coeff (I E : Type*) (m : ℕ) := (k : Fin (m+1)) → (Fin k.val ↪ I) → E

def coupledPolynomial (a : Coeff I E m) (x : I → ℝ) :=
  ∑ k, ∑ i : Fin k.val ↪ I, (∏ j, x (i j)) • a k i

def copyPolynomial (a : Coeff I E m) (y : I → Fin m → ℝ) :=
  ∑ k : Fin (m+1), copyWeight k.val m • ∑ i, ∑ r : Fin k.val ↪ Fin m,
    (∏ j, y (i j) (r j)) • a k i

variable (P : I → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)]
    {Φ : ℝ → ℝ} (hp : ∀ x, 0 ≤ x → 0 ≤ Φ x) (hm : MonotoneOn Φ (Set.Ici 0))
    (hc : ConvexOn ℝ (Set.Ici 0) Φ)

abbrev copies (P : I → Measure ℝ) (m : ℕ) :=
  Measure.pi (fun i => Measure.pi fun _ : Fin m => P i)

include hp hm hc in
/-- Multilinear forms with a fixed copy in each slot. -/
theorem homogeneous_forward (a : (Fin m ↪ I) → E) (ho : 0 < m) :
    (∫⁻ x, ENNReal.ofReal (Φ ‖coupled (form a) x‖) ∂Measure.pi P) ≤
      ∫⁻ y, ENNReal.ofReal (Φ ((2 * (m : ℝ) - 1)^m * ‖decoupled (form a) y‖)) ∂copies P m :=
  convexDecoupling P (form a) (form_measurable a) hp hm hc ho

include hp hm hc in
theorem homogeneous_reverse (a : (Fin m ↪ I) → E) (ho : 0 < m)
    (ha : ∀ i (p : Equiv.Perm (Fin m)), a (p.toEmbedding.trans i) = a i) :
    (∫⁻ y, ENNReal.ofReal (Φ ‖decoupled (form a) y‖) ∂copies P m) ≤
      ∫⁻ x, ENNReal.ofReal (Φ (reverseConstant m * ‖coupled (form a) x‖)) ∂Measure.pi P :=
  convexDecoupling_reverse P (form a) (form_measurable a) (form_symmetric a ha) hp hm hc ho

theorem homogeneous_tail (a : (Fin m ↪ I) → E) (ho : 0 < m) {t : ℝ} (ht : 0 < t) :
    (Measure.pi P) {x | t < ‖coupled (form a) x‖} ≤
      ENNReal.ofReal (tailConstant m) * copies P m {y | t < tailConstant m * ‖decoupled (form a) y‖} :=
  tailDecoupling P (form a) (form_measurable a) ho ht

theorem homogeneous_tail_reverse (a : (Fin m ↪ I) → E) (ho : 0 < m)
    (ha : ∀ i (p : Equiv.Perm (Fin m)), a (p.toEmbedding.trans i) = a i) {t : ℝ} (ht : 0 < t) :
    copies P m {y | t < ‖decoupled (form a) y‖} ≤
      ENNReal.ofReal (tailConstant m) * (Measure.pi P) {x | t < tailConstant m * ‖coupled (form a) x‖} :=
  tailDecoupling_reverse P (form a) (form_measurable a) ho (form_symmetric a ha) ht

def terms (a : Coeff I E m) : Family I ℝ E m := fun k => form (a k)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma polynomial_id (a : Coeff I E m) (hn : m ≤ Fintype.card I) :
    coupled (combine (terms a)) = coupledPolynomial a ∧
      decoupled (combine (terms a)) = copyPolynomial a :=
  ⟨funext (coupled_combine hn (terms a)), funext (decoupled_combine hn (terms a))⟩

include hp hm hc in
/-- Mixed degrees from zero through m. Averaging over distinct copies
builds the required simultaneous symmetry into the lifted kernel. -/
theorem mixed_convex (a : Coeff I E m) (ho : 0 < m) (hn : m ≤ Fintype.card I) :
    ((∫⁻ x, ENNReal.ofReal (Φ ‖coupledPolynomial a x‖) ∂Measure.pi P) ≤
      ∫⁻ y, ENNReal.ofReal (Φ ((2 * (m : ℝ) - 1)^m * ‖copyPolynomial a y‖)) ∂copies P m) ∧
    ((∫⁻ y, ENNReal.ofReal (Φ ‖copyPolynomial a y‖) ∂copies P m) ≤
      ∫⁻ x, ENNReal.ofReal (Φ (reverseConstant m * ‖coupledPolynomial a x‖)) ∂Measure.pi P) := by
  have hf := measurable_combine (terms a) (fun k => form_measurable (a k))
  obtain ⟨hu,hd⟩ := polynomial_id a hn
  rw [← hu, ← hd]
  exact ⟨convexDecoupling P _ hf hp hm hc ho,
    convexDecoupling_reverse P _ hf (combine_symmetric _) hp hm hc ho⟩

/-- Mixed-degree tail comparisons with the copy weights of Giné, Corollary 2.3. -/
theorem mixed_tails (a : Coeff I E m) (ho : 0 < m) (hn : m ≤ Fintype.card I)
    {t : ℝ} (ht : 0 < t) :
    (Measure.pi P) {x | t < ‖coupledPolynomial a x‖} ≤ ENNReal.ofReal (tailConstant m) *
      copies P m {y | t < tailConstant m * ‖copyPolynomial a y‖} ∧
    copies P m {y | t < ‖copyPolynomial a y‖} ≤ ENNReal.ofReal (tailConstant m) *
      (Measure.pi P) {x | t < tailConstant m * ‖coupledPolynomial a x‖} := by
  have hf := measurable_combine (terms a) (fun k => form_measurable (a k))
  obtain ⟨hu,hd⟩ := polynomial_id a hn
  rw [← hu, ← hd]
  exact ⟨tailDecoupling P _ hf ho ht,
    tailDecoupling_reverse P _ hf ho (combine_symmetric _) ht⟩

end SomeBounds.Decoupling.Polynomial
