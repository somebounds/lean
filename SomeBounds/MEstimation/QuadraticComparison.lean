module

public import Mathlib

/-!
# One quadratic displacement controls a Bregman offset

Adapted from David A. Hirshberg, *A Trivial Generalization of Chatterjee’s
Offset Method*, Lemma 3.1. The lower bound on the loss holds globally. The
upper bound need only hold at one displacement. Positive ray scales prevent
division by zero, so rows with zero curvature are allowed.

The main statement is `quadratic_comparison`. The separate `product_gap`
lemma shows how to reuse the quadratic gap for a new loss by changing
only the dispersion argument. The rowwise estimate `clip_row` supplies
such a change for losses with at least linear growth in the left tail.
-/

@[expose] public section

open Real Set MeasureTheory
namespace SomeBounds.MEstimation
universe u w

/-- The common offset and displacement conclusions for either cost. -/
def cost_bounds {E : Type u} (G U : E → ℝ) (v : E) (a C k δ r₀ Y : ℝ) : Prop :=
  (∀ r : ℝ, 0 ≤ r → sSup (G '' {h | U h ≤ r^2}) - r^2 ≤ C+a-(r-√a)^2+k*r^2) ∧
  (δ ≤ r₀ → ∀ x ε, G v-U v-ε ≤ G x-U x →
    (√(U x)-√a)^2 ≤ k*U x + (Y-1)*a + ε)

/-- Directional optimality along a segment. The premise is the comparison
after replacing J of the convex combination by its convex upper bound.
D is half the squared Q-distance from the maximizer to the competitor. -/
theorem support {L C D : ℝ}
    (segment : ∀ s : ℝ, 0 < s → s ≤ 1 → s*(L-C) ≤ s^2*D) : L ≤ C := by
  by_contra! bad
  let s := min 1 ((L-C)/(2*(|D|+1)))
  have p : 0 < s := lt_min one_pos (by have := sub_pos.mpr bad; positivity)
  have ub := (le_div_iff₀ (show 0 < 2*(|D|+1) by positivity)).mp
    (show s ≤ (L-C)/(2*(|D|+1)) from min_le_right _ _)
  have h := segment s p (min_le_left _ _)
  have z : L-C ≤ s*D := (mul_le_mul_iff_right₀ p).mp (by linarith only [h])
  linarith only [ub,z,p,bad,mul_le_mul_of_nonneg_left (le_abs_self D) p.le]

/-- If v maximizes G − R², the offset at a budget r² drops by at least
(r − R v)². This is the argument of Chatterjee (2014), inequality (12),
for any concave gain and nonnegative convex radius. The pointwise form
also covers empty balls and requires no attainment on the boundary. -/
theorem quadratic_gap {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E}
    {G R : E → ℝ} (hG : ConcaveOn ℝ C G) (hR : ConvexOn ℝ C R)
    (hn : ∀ y ∈ C, 0 ≤ R y) {v : E} (hv : v ∈ C)
    (opt : ∀ y ∈ C, G y - R y^2 ≤ G v - R v^2)
    {r : ℝ} {x : E} (hx : x ∈ C) (hr : R x ≤ r) :
    G x - r^2 ≤ G v - R v^2 - (r - R v)^2 := by
  apply support (D := (r - R v)^2)
  intro s hs hs1
  have hs0 := sub_nonneg.mpr hs1
  have hs2 := sub_add_cancel 1 s
  have hmix := hR.1 hv hx hs0 hs.le hs2
  have gain := hG.2 hv hx hs0 hs.le hs2
  have rad := hR.2 hv hx hs0 hs.le hs2
  simp only [smul_eq_mul] at gain rad
  have le := rad.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr hs.le))
  linarith only [gain, opt _ hmix, pow_le_pow_left₀ (hn _ hmix) le 2]

/-- Transport the quadratic gap along a map of competitors. Only the
comparison problem requires a convex radius. -/
theorem transfer_gap {E X : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} {G R : E → ℝ} (hG : ConcaveOn ℝ C G) (hR : ConvexOn ℝ C R)
    (hn : ∀ y ∈ C, 0 ≤ R y) {v : E} (hv : v ∈ C)
    (opt : ∀ y ∈ C, G y - R y^2 ≤ G v - R v^2)
    {F U : X → ℝ} {k : ℝ} (hk : 0 ≤ k)
    (compare : ∀ x, ∃ y ∈ C, R y^2 ≤ U x ∧ F x ≤ G y + k * U x)
    {r : ℝ} (hr : 0 ≤ r) {x : X} (hx : U x ≤ r^2) :
    F x - r^2 ≤ G v - R v^2 - (r - R v)^2 + k * r^2 := by
  obtain ⟨y,hy,hcost,hgain⟩ := compare x
  have gap := quadratic_gap hG hR hn hv opt hy (le_of_sq_le_sq (hcost.trans hx) hr)
  linarith only [gap,hgain,mul_le_mul_of_nonneg_left hx hk]

/-- Only the dispersion argument is clipped. The original competitor
can still be used to evaluate the penalty. -/
theorem clip_row {q β h d : ℝ} (hq : 0 ≤ q) (hb : 0 ≤ β)
    (loss : q*h^2/(2*(1+β*max (-h) 0)) ≤ d) :
    let x := h/(1+β*max (-h) 0)
    q*x^2/2 ≤ d ∧ q*|h-x| ≤ 2*β*d := by
  let a := 1+β*max (-h) 0
  have ha : 1 ≤ a := le_add_of_nonneg_right (mul_nonneg hb (le_max_right _ _))
  have hp : 0 < a := zero_lt_one.trans_le ha
  change q*(h/a)^2/2 ≤ d ∧ q*|h-h/a| ≤ 2*β*d
  constructor
  · apply le_trans _ loss
    change _ ≤ q*h^2/(2*a)
    rw [div_pow]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ q*h^2 by positivity)]
  · have eq : h-h/a = h*(β*max (-h) 0)/a := by field_simp; unfold a; ring
    have pos : 0 ≤ β*max (-h) 0 := mul_nonneg hb (le_max_right _ _)
    rw [eq, abs_div, abs_mul, abs_of_nonneg pos, abs_of_pos hp]
    apply le_trans _ (mul_le_mul_of_nonneg_left loss (by positivity : 0 ≤ 2*β))
    change _ ≤ 2*β*(q*h^2/(2*a))
    have he := mul_le_mul_of_nonneg_left (max_le (neg_le_abs h) (abs_nonneg h))
      (show 0 ≤ q*β*|h| by positivity)
    field_simp
    nlinarith only [he,congrArg (fun t => q*β*t) (sq_abs h)]

/-- The square root of a nonnegative, convex, positively two-homogeneous
cost is convex. The argument uses a slightly larger radius at each point
so directions of zero cost are allowed. -/
theorem convex_radius {E : Type*} [AddCommGroup E] [Module ℝ E] {Q : E → ℝ}
    (hn : ∀ z, 0 ≤ Q z) (hc : ConvexOn ℝ univ Q)
    (hom : ∀ t : ℝ, 0 < t → ∀ z, Q (t • z) = t^2 * Q z) :
    ConvexOn ℝ univ (fun z => Real.sqrt (Q z)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  apply le_of_forall_pos_le_add
  intro ε hε
  let p := Real.sqrt (Q x) + ε
  let q := Real.sqrt (Q y) + ε
  let r := a*p + b*q
  have hp : 0 < p := by unfold p; positivity
  have hq : 0 < q := by unfold q; positivity
  have eq : r = a * Real.sqrt (Q x) + b * Real.sqrt (Q y) + ε := by
    unfold r p q
    linarith only [congrArg (· * ε) hab]
  have hr : 0 < r := by rw [eq]; positivity
  have unit (z : E) {s : ℝ} (hs : 0 < s) (hz : Real.sqrt (Q z) ≤ s) :
      Q (s⁻¹ • z) ≤ 1 := by
    rw [hom _ (inv_pos.mpr hs), inv_pow, inv_mul_le_iff₀ (by positivity : 0 < s^2), mul_one]
    exact (Real.sq_sqrt (hn z)).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hz 2)
  have ab : a*p/r + b*q/r = 1 := by rw [← add_div]; exact div_self hr.ne'
  have mix := hc.2 (mem_univ (p⁻¹ • x)) (mem_univ (q⁻¹ • y))
    (show 0 ≤ a*p/r by positivity) (show 0 ≤ b*q/r by positivity) ab
  rw [smul_smul,smul_smul,show a*p/r*p⁻¹ = r⁻¹*a by field_simp,
    show b*q/r*q⁻¹ = r⁻¹*b by field_simp, mul_smul,mul_smul,← smul_add] at mix
  simp only [smul_eq_mul] at mix
  have hu := mix.trans (add_le_add
    (mul_le_mul_of_nonneg_left (unit x hp (le_add_of_nonneg_right hε.le)) (by positivity))
    (mul_le_mul_of_nonneg_left (unit y hq (le_add_of_nonneg_right hε.le)) (by positivity)))
  rw [mul_one,mul_one,ab,hom _ (inv_pos.mpr hr),inv_pow,
    inv_mul_le_iff₀ (by positivity : 0 < r^2),mul_one] at hu
  rw [← eq]
  exact Real.sqrt_le_iff.mpr ⟨hr.le,hu⟩

/-- Give the dispersion and the penalty separate arguments. For the
dispersion alone take D = 0 and K = λ − J. To include a two-homogeneous
penalty, take D = J and K = λ. The original competitor y remains the
penalty argument, so only its dispersion needs to be compared. -/
theorem product_gap {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {Q L : E → ℝ} {D K B S : F → ℝ}
    (hQ : ConvexOn ℝ univ Q) (hD : ConvexOn ℝ univ D)
    (hL : ConcaveOn ℝ univ L) (hK : ConcaveOn ℝ univ K)
    (qn : ∀ x, 0 ≤ Q x) (dn : ∀ y, 0 ≤ D y)
    (hq : ∀ t : ℝ, 0 < t → ∀ x, Q (t • x) = t^2 * Q x)
    (hd : ∀ t : ℝ, 0 < t → ∀ y, D (t • y) = t^2 * D y)
    {v : E} {w : F} (optQ : ∀ x, L x - Q x ≤ L v - Q v)
    (optD : ∀ y, K y - D y ≤ K w - D w)
    {k : ℝ} (hk : 0 ≤ k)
    (clip : ∀ y, ∃ x, Q x ≤ S y ∧ B y ≤ L x + k*S y)
    {r : ℝ} (hr : 0 ≤ r) {y : F} (hy : S y + D y ≤ r^2) :
    B y + K y - r^2 ≤ L v + K w - (Q v + D w) -
      (r - Real.sqrt (Q v + D w))^2 + k*r^2 := by
  let P (z : E × F) := Q z.1 + D z.2
  let A (z : E × F) := L z.1 + K z.2
  have nonneg (z) : 0 ≤ P z := add_nonneg (qn _) (dn _)
  have hc : ConvexOn ℝ univ P := by
    refine ⟨convex_univ, ?_⟩
    rintro ⟨x,y⟩ _ ⟨x',y'⟩ _ a b ha hb hab
    change Q (a • x + b • x') + D (a • y + b • y') ≤
      a * (Q x + D y) + b * (Q x' + D y')
    rw [mul_add,mul_add,add_add_add_comm]
    exact add_le_add (hQ.2 (mem_univ x) (mem_univ x') ha hb hab)
      (hD.2 (mem_univ y) (mem_univ y') ha hb hab)
  have hg : ConcaveOn ℝ univ A := by
    refine ⟨convex_univ, ?_⟩
    rintro ⟨x,y⟩ _ ⟨x',y'⟩ _ a b ha hb hab
    change a * (L x + K y) + b * (L x' + K y') ≤
      L (a • x + b • x') + K (a • y + b • y')
    rw [mul_add,mul_add,add_add_add_comm]
    exact add_le_add (hL.2 (mem_univ x) (mem_univ x') ha hb hab)
      (hK.2 (mem_univ y) (mem_univ y') ha hb hab)
  have hc' := convex_radius nonneg hc (by
    rintro t ht ⟨x,y⟩
    change Q (t • x) + D (t • y) = t^2 * (Q x + D y)
    rw [hq t ht, hd t ht, mul_add])
  have opt (z : E × F) (_ : z ∈ univ) :
      A z - (Real.sqrt (P z))^2 ≤ A (v,w) - (Real.sqrt (P (v,w)))^2 := by
    rw [Real.sq_sqrt (nonneg _),Real.sq_sqrt (nonneg _)]
    simp only [A,P]
    linarith only [optQ z.1,optD z.2]
  have cmp (u : F) : ∃ z ∈ (univ : Set (E × F)), (Real.sqrt (P z))^2 ≤ S u + D u ∧
      B u + K u ≤ A z + k*(S u + D u) := by
    obtain ⟨x,hx,hb⟩ := clip u
    refine ⟨(x,u),mem_univ _,?_,?_⟩
    · rw [Real.sq_sqrt (nonneg _)]
      exact add_le_add hx le_rfl
    · simp only [A]
      linarith only [hb,mul_nonneg hk (dn u)]
  have gap := transfer_gap (U := fun u => S u + D u) (F := fun u => B u + K u)
    hg hc' (fun _ _ => Real.sqrt_nonneg _) (mem_univ (v,w)) opt hk cmp hr (x := y) hy
  rw [Real.sq_sqrt (nonneg _)] at gap
  exact gap

/-- Positive rays suffice. There is no division by a possibly zero energy. -/
theorem ray {b c l : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (line : ∀ s : ℝ, 0 < s → s*l ≤ s^2*b + c) :
    l ≤ 2*√c*√b := by
  by_cases hl : l ≤ 0
  · exact hl.trans (by positivity)
  have lp := not_le.mp hl
  rcases hb.eq_or_lt with z|p
  · subst b
    have h := line ((c+1)/l) (by positivity)
    rw [div_mul_cancel₀ _ lp.ne',mul_zero,zero_add] at h
    linarith only [h]
  have h := line (l/(2*b)) (by positivity)
  field_simp at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt hb,Real.sq_sqrt hc]
  nlinarith only [h]

theorem euler {j l : ℝ} (hj : 0 ≤ j)
    (line : ∀ s : ℝ, 0 < s → s*l ≤ s^2*j+(l-j)) : l = 2*j := by
  have c : 0 ≤ l-j := by
    have h := line (1/2) (by norm_num)
    linarith only [h,hj]
  have h := ray hj c line
  have g := mul_self_le_mul_self (show 0 ≤ l by linarith only [c,hj]) h
  rw [← sq,← sq,mul_pow,mul_pow,Real.sq_sqrt hj,Real.sq_sqrt c] at g
  nlinarith only [g,sq_nonneg (l - 2*j)]

/-- The global lower bound on the row loss absorbs the negative tail. The
remaining term is Young's inequality applied to v and s h. -/
theorem tamed_row {q β δ v h d s : ℝ} (hq : 0 ≤ q) (hb : 0 ≤ β)
    (hv : |v| ≤ δ) (hs : 0 < s)
    (loss : q*h^2/(2*(1+β*max (-h) 0)) ≤ d) :
    s*(q*v*h-2*β*δ*d) ≤ q*v^2/2+s^2*d := by
  let a := 1+β*max (-h) 0
  have hm : 0 ≤ max (-h) 0 := le_max_right _ _
  have ha : 1 ≤ a := le_add_of_nonneg_right (mul_nonneg hb hm)
  have ap : 0 < a := zero_lt_one.trans_le ha
  have hd : q*h^2 ≤ d*(2*a) := (div_le_iff₀ (by positivity : 0 < 2*a)).mp loss
  have hδ := (abs_nonneg v).trans hv
  have hprod : v*h ≤ δ*|h| := by
    apply (le_abs_self (v*h)).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)
  have hm' : max (-h) 0 ≤ |h| := max_le (neg_le_abs h) (abs_nonneg _)
  have tail : max (-h) 0 * (v*h) ≤ δ*h^2 := by
    calc
      _ ≤ max (-h) 0 * (δ*|h|) := mul_le_mul_of_nonneg_left hprod hm
      _ ≤ |h| * (δ*|h|) := mul_le_mul_of_nonneg_right hm' (by positivity)
      _ = _ := by rw [mul_left_comm, ← sq, sq_abs]
  have cross : 2*(s*q*v*h) ≤ q*v^2+s^2*q*h^2 := by
    linarith only [mul_nonneg hq (sq_nonneg (v - s*h))]
  have extra : 2*(a-1)*(s*q*v*h) ≤ 2*s*β*δ*(q*h^2) := by
    unfold a
    linarith only [mul_le_mul_of_nonneg_left tail (show 0 ≤ s*β*q by positivity)]
  apply (mul_le_mul_iff_right₀ (show 0 < 2*a by positivity)).mp
  linarith only [cross,extra,mul_le_mul_of_nonneg_left hd (sq_nonneg s),
    mul_le_mul_of_nonneg_left hd (show 0 ≤ s*β*δ by positivity),
    mul_le_mul_of_nonneg_right ha (show 0 ≤ q*v^2 by positivity)]

/-- Integrate at fixed scale, so the same inequality applies to a sample
average and to the population budget before taking a supremum. -/
theorem tamed_integral {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (q v h d : Z → ℝ) {β δ s : ℝ} (hb : 0 ≤ β) (hs : 0 < s)
    (hq : ∀ᵐ z ∂μ, 0 ≤ q z) (hv : ∀ᵐ z ∂μ, |v z| ≤ δ)
    (loss : ∀ᵐ z ∂μ, q z*(h z)^2/(2*(1+β*max (-(h z)) 0)) ≤ d z)
    (ip : Integrable (fun z => q z*v z*h z) μ)
    (iv : Integrable (fun z => q z*(v z)^2) μ) (id' : Integrable d μ) :
    s*((∫ z, q z*v z*h z ∂μ)-2*β*δ*(∫ z, d z ∂μ)) ≤
      (∫ z, q z*(v z)^2 ∂μ)/2 + s^2*(∫ z, d z ∂μ) := by
  have e : (∫ z, s*(q z*v z*h z-2*β*δ*d z) ∂μ) ≤
      ∫ z, q z*(v z)^2/2 + s^2*d z ∂μ := by
    apply integral_mono_ae ((ip.sub (id'.const_mul (2*β*δ))).const_mul s)
      ((iv.div_const 2).add (id'.const_mul (s^2)))
    filter_upwards [hq,hv,loss] with z zq zv zd
    exact tamed_row zq hb zv hs zd
  rw [integral_const_mul, integral_sub ip (id'.const_mul _), integral_const_mul,
    integral_add (iv.div_const _) (id'.const_mul _), integral_div, integral_const_mul] at e
  exact e

theorem dispersion {S a C Q B J k : ℝ} (hS : 0 ≤ S) (ha : 0 ≤ a)
    (pair : ∀ s : ℝ, 0 < s → s*(Q-k*S) ≤ a+s^2*S)
    (subgrad : B-Q-J ≤ C) :
    B-J ≤ C+2*√a*√S+k*S := by
  have z := ray hS ha (l := Q-k*S) (fun s hs => by linarith only [pair s hs])
  linarith only [z,subgrad]

theorem total {S a j Q B J k : ℝ} (hS : 0 ≤ S) (ha : 0 ≤ a)
    (hj : 0 ≤ j) (hJ : 0 ≤ J) (hk : 0 ≤ k)
    (pair : ∀ s : ℝ, 0 < s → s*(Q-k*S) ≤ a+s^2*S)
    (subgrad : ∀ s : ℝ, 0 < s → s*(B-Q) ≤ s^2*J+j) :
    B ≤ 2*√(a+j)*√(S+J)+k*(S+J) := by
  have z := ray (add_nonneg hS hJ) (add_nonneg ha hj) (l := B-k*S) (by
    intro s hs
    linarith only [pair s hs, subgrad s hs])
  linarith only [z, mul_nonneg hk hJ]

/-- The supremum at each radius, all approximate fits, and the two-sided
peak bound. Set k = 2 β δ. The local trial bound is needed only for
the last two conclusions. -/
theorem comparison {X : Type*} (G U : X → ℝ) (o v : X) {a C k : ℝ}
    (ha : 0 ≤ a) (hk : 0 ≤ k) (hU : ∀ x, 0 ≤ U x) (origin : U o = 0)
    (major : ∀ x, G x ≤ C+2*√a*√(U x)+k*U x) :
    (∀ r : ℝ, 0 ≤ r → sSup (G '' {x | U x ≤ r^2}) - r^2 ≤ C+a-(r-√a)^2+k*r^2) ∧
    (∀ Y : ℝ, G v = C+2*a → U v ≤ Y*a →
      (∀ x ε, G v-U v-ε ≤ G x-U x →
        (√(U x)-√a)^2 ≤ k*U x + (Y-1)*a + ε) ∧
      (k < 1 → -(Y-1)*a ≤ sSup (Set.range (fun x => G x-U x))-(C+a) ∧
        sSup (Set.range (fun x => G x-U x))-(C+a) ≤ k/(1-k)*a)) := by
  constructor
  · intro r hr
    have ne : (G '' {x | U x ≤ r^2}).Nonempty := ⟨G o, o, origin.le.trans (sq_nonneg _), rfl⟩
    apply sub_le_iff_le_add.mpr
    apply csSup_le ne
    rintro _ ⟨x,hx,rfl⟩
    have le : U x ≤ r^2 := hx
    have sr := Real.sqrt_le_sqrt le
    rw [Real.sqrt_sq hr] at sr
    linarith only [major x,Real.sq_sqrt ha,mul_le_mul_of_nonneg_left le hk,
      mul_le_mul_of_nonneg_left sr (Real.sqrt_nonneg a)]
  intro Y val cost
  constructor
  · intro x ε fit
    linarith only [Real.sq_sqrt ha,Real.sq_sqrt (hU x),major x,val,cost,fit]
  intro small
  have pos : 0 < 1-k := sub_pos.mpr small
  have ub : ∀ z ∈ Set.range (fun x => G x-U x), z ≤ k/(1-k)*a+(C+a) := by
    rintro _ ⟨x,rfl⟩
    have sq : 0 ≤ ((1-k)*√(U x)-√a)^2 := sq_nonneg _
    rw [sub_sq, mul_pow, Real.sq_sqrt (hU x), Real.sq_sqrt ha] at sq
    rw [← sub_le_iff_le_add, div_mul_eq_mul_div, le_div_iff₀ pos]
    linarith only [sq, mul_le_mul_of_nonneg_left (major x) pos.le]
  have mem : G v-U v ∈ Set.range (fun x => G x-U x) := ⟨v,rfl⟩
  exact ⟨by linarith only [val,cost,le_csSup ⟨_,ub⟩ mem], sub_le_iff_le_add.mpr (csSup_le ⟨_,mem⟩ ub)⟩

theorem subgradient {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Q : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (B : E →ₗ[ℝ] ℝ) (J : E → ℝ) (v : E)
    (sym : ∀ h, Q h v = Q v h) (conv : ConvexOn ℝ univ J)
    (opt : ∀ h, B h-Q h h/2-J h ≤ B v-Q v v/2-J v) (h : E) :
    B h-Q v h-J h ≤ B v-Q v v-J v := by
  apply support (D := (Q h h - 2*Q v h + Q v v)/2)
  intro s hs hs1
  have j := conv.2 (show v ∈ (univ : Set E) from mem_univ _) (mem_univ h)
    (sub_nonneg.mpr hs1) hs.le (sub_add_cancel 1 s)
  have o := opt ((1-s) • v + s • h)
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,sym h] at o
  simp only [smul_eq_mul] at j
  linarith only [j,o]

set_option maxHeartbeats 1500000 in
/-- A single quadratic optimizer bounds the entire cost profile. For any convex
penalty it locates the dispersion of every approximate fit and controls the
peak gain. If the penalty is homogeneous of degree two it also locates total
cost. The local upper estimate on the row loss is used only at the optimizer. -/
theorem quadratic_comparison :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] {Z : Type w} [MeasurableSpace Z]
    (μ : Measure Z) (eval : Z → E →ₗ[ℝ] ℝ) (q : Z → ℝ) (d : E → Z → ℝ)
    (Q : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (B : E →ₗ[ℝ] ℝ) (S J : E → ℝ) (v : E)
    (β δ r₀ Y : ℝ),
    0 ≤ β → 0 ≤ δ → 1 ≤ Y →
    (∀ᵐ z ∂μ, 0 ≤ q z) → (∀ᵐ z ∂μ, |eval z v| ≤ δ) →
    (∀ h, Integrable (d h) μ) →
    (∀ h, Integrable (fun z => q z*eval z v*eval z h) μ) →
    (∀ h, S h = ∫ z, d h z ∂μ) →
    (∀ h, Q v h = ∫ z, q z*eval z v*eval z h ∂μ) →
    (∀ h, Q h v = Q v h) →
    (∀ h, ∀ᵐ z ∂μ, q z*(eval z h)^2/(2*(1+β*max (-(eval z h)) 0)) ≤ d h z) →
    (δ ≤ r₀ → ∀ᵐ z ∂μ, d v z ≤ Y*(q z*(eval z v)^2)/2) →
    S 0 = 0 → J 0 = 0 → (∀ h, 0 ≤ J h) → ConvexOn ℝ univ J →
    (∀ h, B h-Q h h/2-J h ≤ B v-Q v v/2-J v) →
    let a := Q v v/2
    let C := B v-Q v v-J v
    let k := 2*β*δ
    cost_bounds (fun h => B h-J h) S v a C k δ r₀ Y ∧
    (δ ≤ r₀ → k < 1 →
      -(Y-1)*a ≤ sSup (Set.range (fun h => B h-J h-S h))-(C+a) ∧
      sSup (Set.range (fun h => B h-J h-S h))-(C+a) ≤ k/(1-k)*a) ∧
    ((∀ t : ℝ, 0 < t → ∀ h, J (t • h) = t^2*J h) →
      cost_bounds B (fun h => S h+J h) v (a+J v) 0 k δ r₀ Y) := by
  intro E _ _ Z _ μ eval q d Q B S J v β δ r₀ Y hb hδ hy hq hv id' ip hS hQ sym lower upper
    s0 j0 hj conv opt a C k
  have pos (h : E) : 0 ≤ S h := by
    rw [hS]
    apply integral_nonneg_of_ae
    filter_upwards [hq,lower h] with z hz hz'
    exact le_trans (by positivity) hz'
  have iv : Integrable (fun z => q z*(eval z v)^2) μ := by
    simpa only [sq,mul_assoc] using ip v
  have qv : Q v v = ∫ z, q z*(eval z v)^2 ∂μ := by
    simpa only [sq,mul_assoc] using hQ v
  have ha : 0 ≤ a := by
    change 0 ≤ Q v v/2
    rw [qv]
    apply div_nonneg _ (show (0:ℝ) ≤ 2 by norm_num)
    apply integral_nonneg_of_ae
    filter_upwards [hq] with z hz
    positivity
  have trial (small : δ ≤ r₀) : S v ≤ Y*a := by
    have z := integral_mono_ae (id' v) ((iv.const_mul Y).div_const 2) (upper small)
    rw [integral_div,integral_const_mul,← qv] at z
    rw [hS]
    change _ ≤ Y*(Q v v/2)
    linarith only [z]
  have pair (h : E) (s : ℝ) (hs : 0 < s) : s*(Q v h-k*S h) ≤ a+s^2*S h := by
    have z := tamed_integral μ q (fun z => eval z v) (fun z => eval z h) (d h)
      hb hs hq hv (lower h) (ip h) iv (id' h)
    rw [← hQ h,← qv,← hS h] at z
    exact z
  have sub := subgradient Q B J v sym conv opt
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  have s := comparison (fun h => B h-J h) S 0 v ha hk pos s0
    (C := C) (fun h => dispersion (pos h) ha (pair h) (sub h))
  have val : B v-J v = C+2*a := by dsimp only [C,a]; ring
  refine ⟨⟨s.1,fun small => (s.2 Y val (trial small)).1⟩,
    fun small => (s.2 Y val (trial small)).2, ?_⟩
  intro hom
  have rayJ (h : E) (t : ℝ) (ht : 0 < t) :
      t*(B h-Q v h) ≤ t^2*J h+(B v-Q v v-J v) := by
    have z := sub (t • h)
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,hom t ht h] at z
    linarith only [z]
  have eu := euler (hj v) (rayJ v)
  have bound (h : E) : B h ≤ 0 + 2*√(a+J v)*√(S h+J h)+k*(S h+J h) := by
    rw [zero_add]
    exact total (pos h) ha (hj v) (hj h) hk (pair h)
      (fun t ht => by linarith only [rayJ h t ht,eu])
  have t := comparison B (fun h => S h+J h) 0 v (add_nonneg ha (hj v)) hk
    (fun h => add_nonneg (pos h) (hj h)) (by simp [s0,j0]) bound
  refine ⟨t.1,fun small => (t.2 Y ?_ ?_).1⟩
  · dsimp only [a]
    linarith only [eu]
  · linarith only [trial small,mul_le_mul_of_nonneg_right hy (hj v)]

end SomeBounds.MEstimation
