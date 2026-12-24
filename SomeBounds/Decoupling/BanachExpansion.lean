import Mathlib

/-!
# The Banach-valued moment expansion

Represent insertion of a label and an observation in one slot by a
linear map on the space of kernels. Insertions in distinct slots commute.
Each step replaces the current seminorm by its mean, its weak standard
deviation or the seminorm on a single summand. The one-row concentration
estimate is an explicit input.
-/

noncomputable section
open Finset
open scoped Classical NNReal
namespace SomeBounds.Decoupling.BanachMoments
variable {L S V : Type*} [Fintype L] [Fintype S] [AddCommGroup V] [Module ℝ V]

/-- The label i has its own probability mass function on S. -/
structure Row (L S V : Type*) [Fintype S] [AddCommGroup V] [Module ℝ V] where
  mass : L → S → ℝ
  pos : ∀ i s, 0 ≤ mass i s
  total : ∀ i, ∑ s, mass i s = 1
  put : L → S → V →ₗ[ℝ] V

namespace Row
variable (r : Row L S V)

def law (x : L → S) := ∏ i, r.mass i (x i)

lemma law_nn (x : L → S) : 0 ≤ r.law x := prod_nonneg fun i _ => r.pos i _

def sumMap (x : L → S) : V →ₗ[ℝ] V := ∑ i, r.put i (x i)

def centered (v : V) : Prop := ∀ i, (∑ s, r.mass i s • r.put i s v) = 0

def mean (N : Seminorm ℝ V) : Seminorm ℝ V :=
  Seminorm.of (fun v => ∑ x, r.law x * N (r.sumMap x v))
    (by
      intro v w
      simp only [map_add,← sum_add_distrib]
      exact sum_le_sum fun x _ => by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (map_add_le_add N _ _) (r.law_nn x))
    (by
      intro a v
      simp only [map_smul,map_smul_eq_mul,mul_sum]
      exact sum_congr rfl fun x _ => mul_left_comm _ _ _)

def unit : Set (L → S → ℝ) := {f | ∑ i, ∑ s, r.mass i s * f i s ^ 2 ≤ 1}

def test (f : L → S → ℝ) : V →ₗ[ℝ] V :=
  ∑ i, ∑ s, (r.mass i s * f i s) • r.put i s

def weak (N : Seminorm ℝ V) : Seminorm ℝ V :=
  ⨆ f : r.unit, N.comp (r.test f.val)

private lemma term_le {f : L → S → ℝ} (hf : f ∈ r.unit) (i : L) (s : S) :
    |r.mass i s * f i s| ≤ 1 := by
  have hn (i) (s) := mul_nonneg (r.pos i s) (sq_nonneg (f i s))
  have h₁ : r.mass i s * f i s ^ 2 ≤ 1 :=
    (single_le_sum (fun t _ => hn i t) (mem_univ s)).trans
      ((single_le_sum (fun j _ => sum_nonneg fun t _ => hn j t) (mem_univ i)).trans hf)
  have h₂ : r.mass i s ≤ 1 :=
    (single_le_sum (fun t _ => r.pos i t) (mem_univ s)).trans_eq (r.total i)
  have h := mul_le_mul h₂ h₁ (hn i s) zero_le_one
  nlinarith [sq_abs (r.mass i s * f i s)]

private lemma sum_le {ι : Type*} (N : Seminorm ℝ V) (T : Finset ι) (v : ι → V) :
    N (∑ i ∈ T, v i) ≤ ∑ i ∈ T, N (v i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (map_add_le_add N _ _).trans (add_le_add le_rfl ih)

lemma weak_bdd (N : Seminorm ℝ V) :
    BddAbove (Set.range fun f : r.unit => N.comp (r.test f.val)) := by
  apply Seminorm.bddAbove_range_iff.mpr
  intro y
  refine ⟨∑ i, ∑ s, N (r.put i s y),?_⟩
  rintro _ ⟨f,rfl⟩
  simp only [Seminorm.comp_apply,test,LinearMap.sum_apply,LinearMap.smul_apply]
  refine (sum_le N _ _).trans (sum_le_sum fun i _ => ?_)
  refine (sum_le N _ _).trans (sum_le_sum fun s _ => ?_)
  rw [map_smul_eq_mul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (apply_nonneg N _) (r.term_le f.property i s)

lemma weak_apply (N : Seminorm ℝ V) (v : V) :
    r.weak N v = ⨆ f : r.unit, N (r.test f.val v) := by
  exact Seminorm.iSup_apply (r.weak_bdd N)
end Row

/-- Product expectation over the rows. The rows nearest to N are
processed first, after conditioning on all later rows. -/
def average : List (Row L S V) → (V → ℝ) → V → ℝ
  | [], F, v => F v
  | r :: rs, F, v => average rs (fun y => ∑ x, r.law x * F (r.sumMap x y)) v

/-- The three branches choose a mean, a weak standard deviation or an
individual summand. In a term with j weak choices and k individual choices
the total power of p is p(j/2+k). -/
def expand (p : ℝ) : List (Row L S V) → Seminorm ℝ V → V → ℝ
  | [], N, v => N v ^ p
  | r :: rs, N, v =>
    expand p rs (r.mean N) v + p^(p/2) * expand p rs (r.weak N) v +
      p^p * ∑ i, ∑ s, r.mass i s * expand p rs (N.comp (r.put i s)) v

def OneRow (r : Row L S V) (p K : ℝ) : Prop :=
  ∀ N : Seminorm ℝ V, ∀ y : V, r.centered y →
    (∑ x, r.law x * (N (r.sumMap x y))^p) ≤
      K^p * ((r.mean N y)^p + p^(p/2) * (r.weak N y)^p +
        p^p * ∑ i, ∑ s, r.mass i s * (N (r.put i s y))^p)

def Compatible (r t : Row L S V) :=
  ∀ i s j a, ∀ v, r.put i s (t.put j a v) = t.put j a (r.put i s v)

variable {r t : Row L S V} {v : V} {p K : ℝ}

lemma Compatible.preserves (h : Compatible r t) (hc : r.centered v) (x : L → S) :
    r.centered (t.sumMap x v) := by
  intro i
  unfold Compatible at h
  simp only [Row.sumMap,LinearMap.sum_apply,map_sum,smul_sum,h]
  rw [sum_comm]
  exact sum_eq_zero fun j _ => by
    simpa only [map_sum,map_smul,map_zero] using congrArg (t.put j (x j)) (hc i)

lemma average_le {rs : List (Row L S V)} (hc : r.centered v)
    (hp : ∀ t ∈ rs, Compatible r t) (f g : V → ℝ)
    (h : ∀ y, r.centered y → f y ≤ g y) :
    average rs f v ≤ average rs g v := by
  induction rs generalizing f g with
  | nil => exact h v hc
  | cons t ts ih =>
    simp only [average]
    exact ih (fun w hw => hp w (.tail t hw)) _ _ fun y hy =>
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (h _ ((hp t (.head _)).preserves hy x)) (t.law_nn _)

lemma average_add (rs : List (Row L S V)) (f g : V → ℝ) :
    average rs (fun y => f y + g y) v = average rs f v + average rs g v := by
  induction rs generalizing f g with
  | nil => rfl
  | cons t ts ih =>
    simp only [average,mul_add,sum_add_distrib]
    exact ih _ _

lemma average_scale (rs : List (Row L S V)) (c : ℝ) (f : V → ℝ) :
    average rs (fun y => c * f y) v = c * average rs f v := by
  induction rs generalizing f with
  | nil => rfl
  | cons t ts ih =>
    simp only [average,mul_left_comm (t.law _) c,← mul_sum]
    exact ih _

lemma average_sum {ι : Type*} [Fintype ι] (rs : List (Row L S V)) (f : ι → V → ℝ) :
    average rs (fun y => ∑ i, f i y) v = ∑ i, average rs (f i) v := by
  induction rs generalizing f with
  | nil => rfl
  | cons t ts ih =>
    simp only [average,mul_sum]
    simp_rw [sum_comm (s := (univ : Finset (L → S))) (t := (univ : Finset ι))]
    exact ih _

/-- Condition on the remaining rows before applying the one-row estimate.
The bound retains the factor for every choice of slots. -/
theorem moment {rs : List (Row L S V)} (hp : 2 ≤ p) (hK : 0 ≤ K)
    (rule : ∀ r ∈ rs, OneRow r p K) (hc : ∀ r ∈ rs, r.centered v)
    (hcmt : rs.Pairwise Compatible) (N : Seminorm ℝ V) :
    average rs (fun y => N y ^ p) v ≤ (K^p)^rs.length * expand p rs N v := by
  have h0 : 0 ≤ p := by linarith
  induction rs generalizing N with
  | nil => simp [average,expand]
  | cons r ts ih =>
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp hcmt
    have step := ih (fun t ht => rule t (.tail r ht)) (fun t ht => hc t (.tail r ht)) h2
    rw [average,expand,List.length_cons,pow_succ',mul_assoc]
    refine (average_le (hc r (.head ts)) h1 _ _ (rule r (.head ts) N)).trans ?_
    rw [average_scale,average_add,average_add,average_scale,average_scale]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_add,mul_add,mul_left_comm _ (p ^ (p/2)),mul_left_comm _ (p^p)]
    refine add_le_add (add_le_add (step (r.mean N)) (mul_le_mul_of_nonneg_left
      (step (r.weak N)) (by positivity))) (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [average_sum,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [average_sum,mul_sum]
    refine sum_le_sum fun s _ => ?_
    rw [average_scale,mul_left_comm _ (r.mass i s)]
    exact mul_le_mul_of_nonneg_left (step (N.comp (r.put i s))) (r.pos i s)

end SomeBounds.Decoupling.BanachMoments

end

/-!
# Canonical arrays on finite observation spaces

Applying the sum maps for all slots sums the kernel on the independent
rows. After every slot has been filled the original argument disappears.
-/

noncomputable section
open Finset
open scoped Classical
namespace SomeBounds.Decoupling.BanachMoments

variable {D L S E : Type*} [Fintype L] [Fintype S] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

abbrev ArraySpace (D L S E : Type*) := (D → L × S) → E

structure Marginals (D L S : Type*) [Fintype S] where
  mass : D → L → S → ℝ
  pos : ∀ d i s, 0 ≤ mass d i s
  total : ∀ d i, ∑ s, mass d i s = 1

variable (P : Marginals D L S)

def insertAt (d : D) (i : L) (s : S) : ArraySpace D L S E →ₗ[ℝ] ArraySpace D L S E where
  toFun h z := h (Function.update z d (i,s))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Marginals.row (d : D) : Row L S (ArraySpace D L S E) :=
  ⟨P.mass d,P.pos d,P.total d,insertAt d⟩

omit [Fintype L] in
lemma distinct {d e : D} (h : d ≠ e) : Compatible (P.row (E := E) d) (P.row e) := by
  intro i s j a v
  funext z
  exact congrArg v (Function.update_comm h (i,s) (j,a) z)

omit [Fintype L] in
lemma centering {h : ArraySpace D L S E} {d : D}
    (hc : ∀ i z, ∑ s, P.mass d i s • h (Function.update z d (i,s)) = 0) :
    (P.row d).centered h := by
  intro i
  funext z
  rw [Finset.sum_apply]
  exact hc i z

/-- The constant K is the constant for a single independent row. The
kernel may depend on every label, and the laws may vary by label and slot. -/
theorem kernel_moment (ds : List D) (hd : ds.Nodup) {p K : ℝ} (hp : 2 ≤ p) (hK : 0 ≤ K)
    (rule : ∀ d ∈ ds, OneRow (P.row (E := E) d) p K)
    (h : ArraySpace D L S E)
    (hc : ∀ d ∈ ds, ∀ i z, ∑ s, P.mass d i s • h (Function.update z d (i,s)) = 0)
    (z : D → L × S) :
    average (ds.map (P.row (E := E))) (fun g => ‖g z‖^p) h ≤
      (K^p)^ds.length * expand p (ds.map (P.row (E := E)))
        ((normSeminorm ℝ E).comp (LinearMap.proj z)) h := by
  have h₁ : (ds.map (P.row (E := E))).Pairwise Compatible := by
    rw [List.pairwise_map]
    exact hd.imp fun h => distinct P h
  rw [← List.length_map (f := P.row (E := E)) (as := ds)]
  refine moment hp hK ?_ ?_ h₁ ((normSeminorm ℝ E).comp (LinearMap.proj z))
  · intro r hr
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hr
    exact rule d hd
  · intro r hr
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hr
    exact centering P (hc d hd)

end SomeBounds.Decoupling.BanachMoments

end

/-!
# Reduction to a finite class of scalar tests

Take one supporting functional per possible outcome of the row. Their
maximum on the sum recovers the seminorm exactly. Their variances are
controlled by testing against the normalized scalar summands themselves.
-/

noncomputable section
open Finset
open scoped Classical
namespace SomeBounds.Decoupling.BanachMoments
variable {L S V : Type*} [Fintype L] [Fintype S] [AddCommGroup V] [Module ℝ V]
variable {p K : ℝ}

def highest (g : (L → S) → L → S → ℝ) (x : L → S) :=
  ⨆ t, |∑ i, g t i (x i)|

/-- The independent empirical-process moment estimate. Both test and
observation sets are finite. The last term uses the sum of the moments. -/
def Empirical (w : L → S → ℝ) (p K : ℝ) :=
  ∀ (g : (L → S) → L → S → ℝ) (σ : ℝ) (b : L → S → ℝ),
    (∀ t i, ∑ s, w i s * g t i s = 0) →
    0 ≤ σ → (∀ t, ∑ i, ∑ s, w i s * (g t i s)^2 ≤ σ^2) →
    (∀ t i s, |g t i s| ≤ b i s) →
    (∑ x, (∏ i, w i (x i)) * highest g x ^ p) ≤
      K^p * ((∑ x, (∏ i, w i (x i)) * highest g x)^p + p^(p/2) * σ^p +
             p^p * ∑ i, ∑ s, w i s * b i s ^ p)

private lemma support (N : Seminorm ℝ V) (v : V) :
    ∃ φ : V →ₗ[ℝ] ℝ, (∀ u, |φ u| ≤ N u) ∧ φ v = N v := by
  let := AddGroupSeminorm.toSeminormedAddCommGroup N.toAddGroupSeminorm
  let : NormedSpace ℝ V := ⟨fun a y => (map_smul_eq_mul N a y).le⟩
  obtain ⟨φ,hφ,hv⟩ := exists_dual_vector'' ℝ v
  refine ⟨φ.toLinearMap,fun u => ?_,hv⟩
  have hu := (φ.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg _) hφ)
  rw [Real.norm_eq_abs] at hu
  exact hu

lemma test_variance (r : Row L S V) (N : Seminorm ℝ V) (v : V)
    (φ : V →ₗ[ℝ] ℝ) (hφ : ∀ y, |φ y| ≤ N y) :
    ∑ i, ∑ s, r.mass i s * φ (r.put i s v)^2 ≤ (r.weak N v)^2 := by
  let c i s := φ (r.put i s v)
  let d := ∑ i, ∑ s, r.mass i s * c i s ^ 2
  change d ≤ _
  rcases le_or_gt d 0 with hd | hd
  · exact hd.trans (sq_nonneg _)
  let f i s := c i s / Real.sqrt d
  have hs := Real.sqrt_pos.mpr hd
  have hf : f ∈ r.unit := by
    change ∑ i, ∑ s, r.mass i s * (c i s / Real.sqrt d)^2 ≤ 1
    simp only [div_pow,Real.sq_sqrt hd.le,← mul_div_assoc,← sum_div]
    exact (div_self hd.ne').le
  have he : φ (r.test f v) = Real.sqrt d := by
    simp only [Row.test,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,smul_eq_mul]
    calc
      _ = d / Real.sqrt d := by
        unfold d
        simp only [sum_div]
        exact sum_congr rfl fun i _ => sum_congr rfl fun s _ => by
          dsimp [f,c,d]
          ring
      _ = _ := (div_eq_iff hs.ne').mpr (by rw [← sq,Real.sq_sqrt hd.le])
  have hw : N (r.test f v) ≤ r.weak N v := by
    rw [r.weak_apply]
    exact le_ciSup (f := fun g : r.unit => N (r.test g.val v))
      (Seminorm.bddAbove_range_iff.mp (r.weak_bdd N) v) ⟨f,hf⟩
  have hh := (hφ (r.test f v)).trans hw
  rw [he,abs_of_pos hs] at hh
  exact (Real.sq_sqrt hd.le).symm.le.trans (pow_le_pow_left₀ hs.le hh 2)

theorem oneRow_of_empirical (r : Row L S V) (h : Empirical r.mass p K) : OneRow r p K := by
  intro N v hv
  choose φ hφ ht using fun x => support N (r.sumMap x v)
  let g t i s := φ t (r.put i s v)
  have hc (t i) : ∑ s, r.mass i s * g t i s = 0 := by
    simpa only [map_sum,map_smul,smul_eq_mul,map_zero,g] using congrArg (φ t) (hv i)
  have he (x : L → S) : highest g x = N (r.sumMap x v) := by
    let : Nonempty (L → S) := ⟨x⟩
    have eq (t) : ∑ i, g t i (x i) = φ t (r.sumMap x v) := by
      simp only [g,Row.sumMap,LinearMap.sum_apply,map_sum]
    unfold highest
    simp_rw [eq]
    apply le_antisymm (ciSup_le fun t => hφ t _)
    exact le_trans (le_of_eq (ht x).symm) ((le_abs_self _).trans
      (le_ciSup (f := fun t => |φ t (r.sumMap x v)|) (Finite.bddAbove_range _) x))
  have hh := h g (r.weak N v) (fun i s => N (r.put i s v)) hc (apply_nonneg _ _)
    (fun t => test_variance r N v (φ t) (hφ t)) (fun t i s => hφ t _)
  simp_rw [he] at hh
  exact hh

variable {D E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The only analytic input here involves scalar tests and a single row. -/
theorem banach_moment (P : Marginals D L S) (ds : List D) (hd : ds.Nodup)
    (hp : 2 ≤ p) (hK : 0 ≤ K) (emp : ∀ d ∈ ds, Empirical (P.mass d) p K)
    (h : ArraySpace D L S E)
    (hc : ∀ d ∈ ds, ∀ i z, ∑ s, P.mass d i s • h (Function.update z d (i,s)) = 0)
    (z : D → L × S) :
    average (ds.map (P.row (E := E))) (fun g => ‖g z‖^p) h ≤
      (K^p)^ds.length * expand p (ds.map (P.row (E := E)))
        ((normSeminorm ℝ E).comp (LinearMap.proj z)) h :=
  kernel_moment P ds hd hp hK (fun d hd => oneRow_of_empirical _ (emp d hd)) h hc z

end SomeBounds.Decoupling.BanachMoments

end
