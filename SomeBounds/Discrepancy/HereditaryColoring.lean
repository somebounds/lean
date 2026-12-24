module

public import SomeBounds.Chaining.FiniteDudley
public import SomeBounds.Discrepancy.MendelsonPartialColoring

/-!
# Coloring a class and two auxiliary rows together

A partial coloring leaves a smaller problem on the uncolored coordinates.
At each step, enlarge the class by two rows, scaled so their final signed
sums stay bounded by a universal constant. The remaining rows pay the cost
of the entropy integral. This is the deterministic part of the weighted
hereditary discrepancy argument in *The Balancing Act in Causal Inference,
Part II*.
-/

@[expose] public noncomputable section

open Finset Set MeasureTheory
open scoped ENNReal
open MendelsonPartialColoring (distSq packSizes packing mendelsonDensity)
open FiniteDudley (HasNet entropyHeight)
namespace SomeBounds.Discrepancy

/-! ## From partial colorings to a full coloring -/

section

theorem density_nonneg (k D : ℝ) : 0 ≤ mendelsonDensity k D := by
  unfold mendelsonDensity
  split <;> positivity

/-- All packing scales with at most A points cost at most a constant times
A/k. This gives a summable charge along a geometrically decreasing sequence
of active dimensions. -/
theorem density_le_ratio {k D : ℝ} (hk : 0 < k) (hD : 0 < D) :
    mendelsonDensity k D ≤ (2*Real.exp 1)*(D/k) := by
  unfold mendelsonDensity
  split_ifs with h
  · have z : 1 ≤ D/k := (one_le_div hk).mpr h
    rw [mul_div_assoc,Real.log_mul (Real.exp_pos _).ne' (div_pos hD hk).ne',Real.log_exp]
    have hz := Real.log_le_sub_one_of_pos (div_pos hD hk)
    have sq : Real.sqrt (1+Real.log (D/k)) ≤ D/k := by
      apply Real.sqrt_le_iff.mpr ⟨(div_pos hD hk).le,?_⟩
      nlinarith [mul_nonneg (sub_nonneg.mpr z) (div_pos hD hk).le]
    have e := Real.add_one_le_exp (1:ℝ)
    exact sq.trans ((le_mul_iff_one_le_left (div_pos hD hk)).mpr (by linarith))
  · let a := Real.sqrt (k/D)
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have ha2 : a^2 = k/D := Real.sq_sqrt (div_pos hk hD).le
    have taylor := Real.quadratic_le_exp_of_nonneg ha
    have kD : k/D ≤ 2*Real.exp a := by rw [← ha2]; nlinarith
    have he := mul_le_mul_of_nonneg_left ((div_le_iff₀ hD).mp kD) (Real.exp_pos 1).le
    rw [Real.exp_sub]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    rw [show (2*Real.exp 1)*(D/k)*Real.exp (Real.sqrt (k/D)) =
      (2*Real.exp 1*D*Real.exp a)/k by dsimp [a]; ring]
    exact (le_div_iff₀ hk).mpr (by linarith only [he])

/-- When a packing has at least two points the density is bounded by a
constant times the square root of its log cardinality. -/
theorem density_le_entropy {k D : ℝ} (hk : 1 ≤ k) (hD : 2 ≤ D) :
    mendelsonDensity k D ≤ 2*Real.sqrt (Real.log D) := by
  have dk : 0 < D := by linarith
  have kk : 0 < k := by linarith
  have loghalf : 1/2 ≤ Real.log D := by
    apply le_trans _ (Real.log_le_log (by norm_num) hD)
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at h ⊢
    exact h
  have r := Real.sq_sqrt (by linarith : 0 ≤ Real.log D)
  have hr := Real.sqrt_nonneg (Real.log D)
  unfold mendelsonDensity
  split_ifs with h
  · rw [Real.log_div (mul_pos (Real.exp_pos _) dk).ne' kk.ne',
      Real.log_mul (Real.exp_pos _).ne' dk.ne', Real.log_exp]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [Real.log_nonneg hk]⟩
  · have h₁ := Real.one_le_sqrt.mpr ((one_le_div dk).mpr (le_of_not_ge h))
    have h₂ := Real.exp_le_one_iff.mpr (sub_nonpos.mpr h₁)
    apply h₂.trans
    by_contra! small
    have bad := mul_self_lt_mul_self hr (show Real.sqrt (Real.log D) < 1/2 by linarith)
    nlinarith

/-- A coloring on the complement of R and a coloring on R combine without
changing any previously assigned sign. -/
theorem complete_coloring {ι : Type*} [DecidableEq ι] (F : Set (ι → ℝ)) (I : Finset ι)
    (V : ℕ → ℝ) (h0 : 0 ≤ V 0)
    (step : ∀ S ⊆ I, S.Nonempty → ∃ R ⊆ S, R.card < S.card ∧
      ∃ e : ι → Bool, ∀ f ∈ F, |∑ i ∈ S \ R, (if e i then (1:ℝ) else -1)*f i|
        ≤ V S.card - V R.card) :
    ∃ e : ι → Bool, ∀ f ∈ F, |∑ i ∈ I, (if e i then (1:ℝ) else -1)*f i| ≤ V I.card := by
  classical
  suffices result : ∀ k, ∀ S ⊆ I, S.card = k → ∃ e : ι → Bool,
      ∀ f ∈ F, |∑ i ∈ S, (if e i then (1:ℝ) else -1)*f i| ≤ V S.card from
    result I.card I Finset.Subset.rfl rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hs hk
    rcases S.eq_empty_or_nonempty with hz | hn
    · subst S
      exact ⟨fun _ => false,fun _ _ => by simpa using h0⟩
    obtain ⟨R,hr,lt,e,he⟩ := step S hs hn
    obtain ⟨e',he'⟩ := ih R.card (lt.trans_eq hk) R (hr.trans hs) rfl
    let c := fun i => if i ∈ R then e' i else e i
    refine ⟨c,fun f hf => ?_⟩
    have add := sum_sdiff hr (f := fun i => (if c i then (1:ℝ) else -1)*f i)
    rw [← add]
    refine (abs_add_le _ _).trans ?_
    have outside : (∑ i ∈ S \ R, (if c i then (1:ℝ) else -1)*f i) =
        ∑ i ∈ S \ R, (if e i then (1:ℝ) else -1)*f i :=
      sum_congr rfl (fun i hi => by simp [c,(mem_sdiff.mp hi).2])
    have inside : (∑ i ∈ R, (if c i then (1:ℝ) else -1)*f i) =
        ∑ i ∈ R, (if e' i then (1:ℝ) else -1)*f i :=
      sum_congr rfl (fun i hi => by simp [c,hi])
    rw [outside,inside]
    linarith [he f hf,he' f hf]

def coarsePotential (k : ℕ) : ℝ := if k = 0 then 0 else 2 - 1/Real.sqrt k

theorem potential_nonneg (k : ℕ) : 0 ≤ coarsePotential k := by
  by_cases h : k = 0
  · simp [coarsePotential,h]
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  have h' := Real.one_le_sqrt.mpr k1
  simp only [coarsePotential,ite_eq_right h]
  linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) h']

theorem potential_le_two (k : ℕ) : coarsePotential k ≤ 2 := by
  unfold coarsePotential
  split <;> norm_num

theorem stage_potential {k j : ℕ} (hk : 0 < k) (hj : 4*j ≤ 3*k) :
    1/Real.sqrt k ≤ 8*(coarsePotential k - coarsePotential j) ∧
    Real.sqrt k ≤ 8*(Real.sqrt k - Real.sqrt j) := by
  have k1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have rk := Real.one_le_sqrt.mpr k1
  have kp : 0 < Real.sqrt k := by linarith
  have rj := Real.sqrt_nonneg (j:ℝ)
  have jsq := Real.sq_sqrt (by positivity : 0 ≤ (j:ℝ))
  have ksq := Real.sq_sqrt (by positivity : 0 ≤ (k:ℝ))
  have h : 4*(j:ℝ) ≤ 3*k := by exact_mod_cast hj
  have shrink : 8*Real.sqrt j ≤ 7*Real.sqrt k := by
    by_contra! bad
    have sqbad := mul_self_lt_mul_self (by positivity : 0 ≤ 7*Real.sqrt k) bad
    nlinarith only [h,jsq,ksq,k1,sqbad]
  refine ⟨?_,by linarith⟩
  rw [coarsePotential,ite_eq_right hk.ne']
  by_cases j0 : j = 0
  · rw [j0,show coarsePotential 0 = 0 by simp [coarsePotential],sub_zero]
    linarith only [(div_le_one kp).mpr rk]
  · rw [coarsePotential,ite_eq_right j0]
    have jp : 0 < Real.sqrt j := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero j0)
    field_simp
    linarith

end

/-! ## Empirical covering and packing -/

section

variable {ι A : Type*}

theorem packing_of_net [Nonempty A] (I : Finset ι) (v : A → ι → ℝ) {t : ℝ} {m : ℕ}
    (net : HasNet (distSq I v) ((t/2)^2) m) :
    1 ≤ packing I v t ∧ packing I v t ≤ m := by
  classical
  obtain ⟨C,hC,cover⟩ := net
  choose center mem near using cover
  have ub : ∀ k ∈ packSizes I v t, k ≤ m := by
    rintro _ ⟨S,rfl,sep⟩
    refine (card_le_card_of_injOn center (fun a _ => mem a) ?_).trans hC
    intro a ha b hb same
    by_contra ne
    have h := sep a ha b hb ne
    have h' : distSq I v a b ≤ 2*distSq I v a (center a) + 2*distSq I v b (center b) := by
      rw [same]
      unfold distSq
      rw [mul_sum,mul_sum,← sum_add_distrib]
      exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (v a i+v b i-2*v (center b) i)]
    linarith [near a,near b]
  have one : 1 ∈ packSizes I v t := by
    refine ⟨{Classical.arbitrary A},by simp,?_⟩
    simp
  exact ⟨le_csSup ⟨m,ub⟩ one,csSup_le ⟨1,one⟩ ub⟩

def scaledRows (v : A → ι → ℝ) (L : ℝ) (a : A) (i : ι) := v a i/L

theorem distSq_scaled (I : Finset ι) (v : A → ι → ℝ) (L : ℝ) (a b : A) :
    distSq I (scaledRows v L) a b = distSq I v a b/L^2 := by
  simp only [distSq,scaledRows,← sub_div,div_pow,sum_div]

theorem scaled_net (I : Finset ι) (v : A → ι → ℝ) {L t : ℝ} (hL : 0 < L) {m : ℕ}
    (h : HasNet (distSq I v) ((L*t/2)^2) m) :
    HasNet (distSq I (scaledRows v L)) ((t/2)^2) m := by
  obtain ⟨C,hC,net⟩ := h
  refine ⟨C,hC,fun a => ?_⟩
  obtain ⟨b,hb,hd⟩ := net a
  exact ⟨b,hb,by rw [distSq_scaled]; apply (div_le_iff₀ (sq_pos_of_pos hL)).mpr; linarith⟩

def J (N : ℝ → ℕ) (t : ℝ) := ∫ u in Ioc 0 (min t 1), entropyHeight N u

def Mendelson35 (ι A : Type*) [DecidableEq ι] (C : ℝ) : Prop :=
  ∀ (I : Finset ι) (v : A → ι → ℝ), 2 ≤ I.card → (∃ a, ∀ i ∈ I, v a i = 0) →
    ∀ diam : ℝ, IsLUB (range fun ab : A × A => Real.sqrt (distSq I v ab.1 ab.2)) diam →
    ∃ R ⊆ I, I.card ≤ 4*R.card ∧ 4*R.card ≤ 3*I.card ∧ ∃ e : ι → Bool,
      ∀ a, ENNReal.ofReal |∑ i ∈ I \ R, (if e i then (1:ℝ) else -1)*v a i| ≤
        ENNReal.ofReal C * ∫⁻ t in Ioc 0 diam,
          ENNReal.ofReal (mendelsonDensity I.card (packing I v t))

theorem entropy_nonneg (N : ℝ → ℕ) (t : ℝ) : 0 ≤ J N t :=
  integral_nonneg fun _ => Real.sqrt_nonneg _

/-- A profile of ordinary empirical L² covering numbers, in the original
unscaled coordinates. The shared HasNet predicate uses squared distances. -/
def EmpiricalCovers (I : Finset ι) (v : A → ι → ℝ) (B : ℝ) (N : ℝ → ℕ) :=
  ∀ S ⊆ I, S.Nonempty → ∀ t ∈ Ioc (0:ℝ) 1,
    HasNet (distSq S v) ((B*Real.sqrt S.card*t)^2) (N t)

def stageConstant (C : ℝ) := 4*(1+C)*(1+Real.exp 1)

theorem stageConstant_ge_one {C : ℝ} (hC : 0 ≤ C) : 1 ≤ stageConstant C := by
  unfold stageConstant
  nlinarith [Real.exp_pos 1,mul_nonneg hC (Real.exp_pos 1).le]

end

/-! ## Two extra rows -/

section

/-- Two arbitrary data-dependent directions, with a common real multiplier. -/
def withAux {A ι : Type*} (v : A → ι → ℝ) (u : Bool → ι → ℝ) (L : ℝ) :
    A ⊕ Bool → ι → ℝ := Sum.elim v (fun b i => L*u b i)

theorem withAux_net {A ι : Type*} (I : Finset ι) (v : A → ι → ℝ) (u : Bool → ι → ℝ)
    (L : ℝ) {t : ℝ} (ht : 0 ≤ t) {m : ℕ} (h : HasNet (distSq I v) t m) :
    HasNet (distSq I (withAux v u L)) t (m+2) := by
  classical
  obtain ⟨S,hS,net⟩ := h
  refine ⟨insert (.inr false) (insert (.inr true) (S.image Sum.inl)),?_,?_⟩
  · have h₁ := card_insert_le (Sum.inr false : A ⊕ Bool) (insert (.inr true) (S.image Sum.inl))
    have h₂ := card_insert_le (Sum.inr true : A ⊕ Bool) (S.image Sum.inl)
    have h₃ := card_image_le (s := S) (f := (Sum.inl : A → A ⊕ Bool))
    omega
  · rintro (a|b)
    · obtain ⟨g,hg,hd⟩ := net a
      exact ⟨.inl g,mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨g,hg,rfl⟩)),hd⟩
    · exact ⟨.inr b,by cases b <;> simp,by simpa [distSq] using ht⟩

/-- At ordinary scales only the class contributes to the fine entropy term.
Above its diameter, the active subset of k columns sees at most three points. -/
theorem withAux_integral {D : ℝ → ℕ} {k m : ℕ} (hk : 0 < k) (hm : 1 ≤ m)
    {N : ℝ → ℕ} (hN : IntegrableOn (entropyHeight N) (Ioc 0 1))
    {w R d : ℝ} (hR : 1 ≤ R) (hd : d ≤ R)
    (allN : ∀ t ∈ Ioc (0:ℝ) 1, 1 ≤ D t ∧ D t ≤ N t+2)
    (coarse : ∀ t ∈ Ioc (0:ℝ) 1, w < t → D t ≤ m+2)
    (large : ∀ t ∈ Ioc (1:ℝ) R, 1 ≤ D t ∧ D t ≤ 3) :
    (∫⁻ t in Ioc 0 d, ENNReal.ofReal (mendelsonDensity k (D t))) ≤
      ENNReal.ofReal ((6*Real.exp 1)*((m+R)/k) + 4*J N w) := by
  let K : ℝ := 6*Real.exp 1
  let S := Ioc (0:ℝ) (min w 1)
  let fine := S.indicator (entropyHeight N)
  let inner := (Ioc (0:ℝ) 1).indicator (fun _ : ℝ => K*(m/k))
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have mp : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have Kp : 0 ≤ K := by dsimp [K]; positivity
  have cheap {p : ℕ} (hp : 1 ≤ p) {M : ℝ} (h : (p:ℝ) ≤ 3*M) :
      mendelsonDensity k p ≤ K*(M/k) := by
    have pp : 0 < (p:ℝ) := by exact_mod_cast hp
    have z := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h kp.le) (by positivity : 0 ≤ 2*Real.exp 1)
    exact (density_le_ratio kp pp).trans (z.trans_eq (by dsimp [K]; ring))
  have fn (t : ℝ) : 0 ≤ fine t := indicator_nonneg (fun _ _ => Real.sqrt_nonneg _) t
  have inn (t : ℝ) : 0 ≤ inner t := indicator_nonneg (fun _ _ => mul_nonneg Kp
    (div_nonneg (Nat.cast_nonneg _) kp.le)) t
  have sing (t : ℝ) (ht : t ∈ Ioc (0:ℝ) R) :
      mendelsonDensity k (D t) ≤ K/k + inner t + 4*fine t := by
    by_cases t1 : t ≤ 1
    · have ht1 : t ∈ Ioc (0:ℝ) 1 := ⟨ht.1,t1⟩
      rw [show inner t = K*(m/k) from indicator_of_mem ht1 _]
      obtain ⟨pos,leN⟩ := allN t ht1
      have small (le : D t ≤ m+2) : mendelsonDensity k (D t) ≤ K*(m/k) := cheap pos
        (by have h : (D t:ℝ) ≤ m+2 := by exact_mod_cast le
            linarith)
      by_cases inside : t ∈ S
      · rw [show fine t = entropyHeight N t from indicator_of_mem inside _]
        by_cases p : N t ≤ 1
        · have h := small (by omega)
          linarith [div_nonneg Kp kp.le,show 0 ≤ entropyHeight N t from Real.sqrt_nonneg _]
        have n : (2:ℝ) ≤ N t := by exact_mod_cast (show 2 ≤ N t by omega)
        by_cases p' : D t ≤ 1
        · have h := small (by omega)
          linarith [div_nonneg Kp kp.le,show 0 ≤ entropyHeight N t from Real.sqrt_nonneg _]
        have p2 : (2:ℝ) ≤ D t := by exact_mod_cast (show 2 ≤ D t by omega)
        have ls : (D t:ℝ) ≤ (N t:ℝ)^2 := by
          have le : (D t:ℝ) ≤ N t + 2 := by exact_mod_cast leN
          nlinarith [mul_nonneg (show 0 ≤ (N t:ℝ)-2 by linarith) (show 0 ≤ (N t:ℝ) by positivity)]
        have logle := Real.log_le_log (show 0 < (D t:ℝ) by linarith) ls
        rw [Real.log_pow] at logle
        norm_num at logle
        have root : Real.sqrt (Real.log (D t)) ≤ 2*entropyHeight N t := by
          apply Real.sqrt_le_iff.mpr ⟨by dsimp [entropyHeight]; positivity,?_⟩
          dsimp [entropyHeight]
          rw [mul_pow,Real.sq_sqrt (Real.log_nonneg (by linarith))]
          linarith [Real.log_nonneg (show (1:ℝ) ≤ N t by linarith)]
        have dl := density_le_entropy (show (1:ℝ) ≤ k by exact_mod_cast hk) p2
        linarith only [dl,root,div_nonneg Kp kp.le,mul_nonneg Kp (div_nonneg (Nat.cast_nonneg m) kp.le)]
      · have wt : w < t := lt_of_not_ge fun h => inside ⟨ht.1,le_min h t1⟩
        linarith only [small (coarse t ht1 wt),div_nonneg Kp kp.le,fn t]
    · obtain ⟨hp,le⟩ := large t ⟨lt_of_not_ge t1,ht.2⟩
      have h := cheap hp (M := 1) (by norm_num; exact_mod_cast le)
      rw [← mul_div_assoc, mul_one] at h
      linarith only [h,inn t,fn t]
  have SR : S ⊆ Ioc (0:ℝ) R := Ioc_subset_Ioc_right ((min_le_right _ _).trans hR)
  have sub : Ioc (0:ℝ) 1 ⊆ Ioc 0 R := Ioc_subset_Ioc_right hR
  have ifine : Integrable fine :=
    (hN.mono_set (Ioc_subset_Ioc_right (min_le_right _ _))).integrable_indicator measurableSet_Ioc
  have ii : Integrable inner := (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc
  have ic : IntegrableOn (fun _ : ℝ => K/k) (Ioc 0 R) := integrableOn_const (by simp)
  have iTot : IntegrableOn (fun t => K/k+inner t+4*fine t) (Ioc 0 R) := (ic.add ii.integrableOn).add (ifine.const_mul 4).integrableOn
  have hfin : (∫ t in Ioc 0 R, fine t) = J N w := by
    rw [show fine = S.indicator (entropyHeight N) from rfl,setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr SR]
    rfl
  have hinn : (∫ t in Ioc 0 R, inner t) = K*(m/k) := by
    rw [show inner = (Ioc (0:ℝ) 1).indicator (fun _ => K*(m/k)) from rfl,
      setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr sub]
    simp
  calc
    _ ≤ ∫⁻ t in Ioc (0:ℝ) R, ENNReal.ofReal (mendelsonDensity k (D t)) :=
      lintegral_mono_set (Ioc_subset_Ioc_right hd)
    _ ≤ ∫⁻ t in Ioc (0:ℝ) R, ENNReal.ofReal (K/k+inner t+4*fine t) :=
      setLIntegral_mono' measurableSet_Ioc fun t ht => ENNReal.ofReal_le_ofReal (sing t ht)
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal iTot (ae_of_all _ fun t =>
        add_nonneg (add_nonneg (div_nonneg Kp kp.le) (inn t)) (mul_nonneg (by norm_num) (fn t))),
        integral_add (f := fun t => K/k+inner t) (ic.add ii.integrableOn) (ifine.const_mul 4).integrableOn,
        integral_add ic ii.integrableOn,integral_const_mul 4 fine,hfin,hinn]
      congr 1
      simp [Real.volume_real_Ioc_of_le (zero_le_one.trans hR),K]
      ring

end

/-! ## The coloring bound -/

section

variable {A ι : Type*} [DecidableEq ι]

/-- The two auxiliary rows have amplitude B*R. Their contribution to the
stage bound is charged at the coarse rate R/√k. -/
theorem withAux_step (I : Finset ι) (hi : I.Nonempty) (v : A → ι → ℝ) (u : Bool → ι → ℝ)
    {C B R : ℝ} (pc : Mendelson35 ι (A ⊕ Bool) C) (hC : 0 ≤ C) (hB : 0 < B) (hR : 1 ≤ R)
    (zero : ∃ a, ∀ i ∈ I, v a i = 0) (bound : ∀ a i, i ∈ I → |v a i| ≤ B)
    (ub : ∀ a i, i ∈ I → |u a i| ≤ 1)
    {N : ℝ → ℕ} (hN : IntegrableOn (entropyHeight N) (Ioc 0 1)) {m : ℕ} (hm : 1 ≤ m)
    (nets : ∀ t ∈ Ioc (0:ℝ) 1, HasNet (distSq I v) ((B*Real.sqrt I.card*t)^2) (N t))
    (w : ℝ) (coarse : ∀ t ∈ Ioc (0:ℝ) 1, w < t →
      HasNet (distSq I v) ((B*Real.sqrt I.card*t)^2) m) :
    ∃ S ⊆ I, 4*S.card ≤ 3*I.card ∧ ∃ e : ι → Bool, ∀ a,
      |∑ i ∈ I \ S, (if e i then (1:ℝ) else -1)*(withAux v u (B*R) a i)| ≤
      4*stageConstant C * B * (((m:ℝ)+R)/Real.sqrt I.card + Real.sqrt I.card*J N w) := by
  classical
  let k : ℝ := I.card
  let L := 2*B*Real.sqrt k
  let aug := withAux v u (B*R)
  let g := scaledRows aug L
  have kp : 0 < k := Nat.cast_pos.mpr hi.card_pos
  have rp := Real.sqrt_pos.mpr kp
  have Lp : 0 < L := by dsimp [L]; positivity
  have BR : B ≤ B*R := by simpa using mul_le_mul_of_nonneg_left hR hB.le
  have BRp := hB.le.trans BR
  have bound' (a : A ⊕ Bool) (i : ι) (h : i ∈ I) : |aug a i| ≤ B*R := by
    cases a with
    | inl a => exact (bound a i h).trans BR
    | inr b =>
      change |B*R*u b i| ≤ B*R
      simpa [abs_mul,abs_of_nonneg BRp] using mul_le_mul_of_nonneg_left (ub b i h) BRp
  have sc := stageConstant_ge_one hC
  have mp : (0:ℝ) ≤ m := Nat.cast_nonneg _
  by_cases small : I.card < 2
  · have one : I.card = 1 := by have := hi.card_pos; omega
    refine ⟨∅,empty_subset _,by simp,fun _ => true,fun a => ?_⟩
    simp only [Finset.sdiff_empty,ite_true,one_mul,one,Nat.cast_one,Real.sqrt_one,div_one]
    calc
      _ ≤ ∑ i ∈ I, |aug a i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ I, B*R := sum_le_sum (bound' a)
      _ = B*R := by simp [one]
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right (show 1 ≤ 4*stageConstant C by linarith) BRp
        nlinarith only [this,mul_nonneg (mul_nonneg (show 0 ≤ 4*stageConstant C by linarith) hB.le)
          (add_nonneg mp (entropy_nonneg N w))]
  have diam (a b : A ⊕ Bool) : distSq I g a b ≤ R^2 := by
    rw [show distSq I g a b = distSq I aug a b/L^2 from distSq_scaled ..]
    apply (div_le_iff₀ (sq_pos_of_pos Lp)).mpr
    calc
      _ ≤ ∑ _i ∈ I, (2*(B*R))^2 := sum_le_sum (fun i hi' => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
          (show |aug a i| + |aug b i| ≤ 2*(B*R) by linarith [bound' a i hi',bound' b i hi'])) 2)
      _ = _ := by simp [L,k,mul_pow,Real.sq_sqrt]; ring
  let D := range fun ab : (A ⊕ Bool) × (A ⊕ Bool) => Real.sqrt (distSq I g ab.1 ab.2)
  have dBound : R ∈ upperBounds D := by
    rintro _ ⟨⟨a,b⟩,rfl⟩
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hR,diam a b⟩
  have ne : D.Nonempty := range_nonempty _
  obtain ⟨z,hz⟩ := zero
  obtain ⟨S,sub,_,shrink,e,he⟩ := pc I g (by omega)
    ⟨Sum.inl z,fun i h => by simp [g,scaledRows,aug,withAux,hz i h]⟩ (sSup D) (isLUB_csSup ne ⟨R,dBound⟩)
  have scaleNet {t : ℝ} {l : ℕ} (net : HasNet (distSq I v) ((B*Real.sqrt k*t)^2) l) :
      HasNet (distSq I g) ((t/2)^2) (l+2) := by
    apply scaled_net I aug Lp
    convert withAux_net I v u (B*R) (sq_nonneg _) net using 1
    dsimp [L]
    ring
  have bigNet (t : ℝ) (ht : 1 < t) : HasNet (distSq I v) ((B*Real.sqrt k*t)^2) 1 := by
    refine ⟨{z},by simp,fun a => ⟨z,by simp,?_⟩⟩
    calc
      _ ≤ ∑ _i ∈ I, B^2 := by
        apply sum_le_sum
        intro i hi'
        simp only [hz i hi',sub_zero]
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (bound a i hi') 2
      _ = (B*Real.sqrt k)^2 := by simp [k,mul_pow,Real.sq_sqrt,mul_comm]
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hB.le rp.le)
        (by simpa using mul_le_mul_of_nonneg_left ht.le (mul_nonneg hB.le rp.le)) 2
  have integ := withAux_integral hi.card_pos hm hN hR (csSup_le ne dBound)
    (fun t ht => packing_of_net I g (scaleNet (nets t ht)))
    (fun t ht hw => (packing_of_net I g (scaleNet (coarse t ht hw))).2)
    (fun t ht => packing_of_net I g (scaleNet (bigNet t ht.1)))
  have normR : 0 ≤ (6*Real.exp 1)*(((m:ℝ)+R)/k) + 4*J N w :=
    add_nonneg (mul_nonneg (by positivity) (div_nonneg (add_nonneg mp (zero_le_one.trans hR)) kp.le))
      (mul_nonneg (by norm_num) (entropy_nonneg N w))
  refine ⟨S,sub,shrink,e,fun a => ?_⟩
  have realEst := (he a).trans (mul_le_mul_right integ (ENNReal.ofReal C))
  rw [← ENNReal.ofReal_mul hC] at realEst
  have est := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC normR)).mp realEst
  have id : (∑ i ∈ I \ S, (if e i then (1:ℝ) else -1)*g a i) =
      (∑ i ∈ I \ S, (if e i then (1:ℝ) else -1)*aug a i)/L := by simp only [g,scaledRows,← mul_div_assoc,sum_div]
  rw [id,abs_div,abs_of_pos Lp] at est
  refine ((div_le_iff₀ Lp).mp est).trans ?_
  have ratio : Real.sqrt k / k = 1/Real.sqrt k := by
    field_simp [kp.ne',rp.ne']
    nlinarith only [Real.sq_sqrt kp.le]
  have exactScale : C*((6*Real.exp 1)*(((m:ℝ)+R)/k)+4*J N w)*L =
      B*((12*C*Real.exp 1)*(((m:ℝ)+R)/Real.sqrt k)+(8*C)*(Real.sqrt k*J N w)) := by
    calc
      _ = B*((12*C*Real.exp 1)*(((m:ℝ)+R)*(Real.sqrt k/k))+(8*C)*(Real.sqrt k*J N w)) := by dsimp [L]; ring
      _ = _ := by rw [ratio]; ring
  rw [exactScale]
  have c₁ : 12*C*Real.exp 1 ≤ 4*stageConstant C := by
    dsimp [stageConstant]; nlinarith [Real.exp_pos 1,mul_nonneg hC (Real.exp_pos 1).le]
  have c₂ : 8*C ≤ 4*stageConstant C := by
    dsimp [stageConstant]; nlinarith [Real.exp_pos 1,mul_nonneg hC (Real.exp_pos 1).le]
  have h := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right c₁ (div_nonneg (add_nonneg mp (zero_le_one.trans hR)) rp.le))
    (mul_le_mul_of_nonneg_right c₂ (mul_nonneg rp.le (entropy_nonneg N w)))) hB.le
  change _ ≤ 4*stageConstant C*B*(((m:ℝ)+R)/Real.sqrt k + Real.sqrt k*J N w)
  linarith only [h]

/-- Sum partial colorings, retaining the same multiplier on both auxiliary rows
at every stage. -/
theorem withAux_coloring (I : Finset ι) (v : A → ι → ℝ) (u : Bool → ι → ℝ)
    {C B R : ℝ} (pc : Mendelson35 ι (A ⊕ Bool) C) (hC : 0 ≤ C) (hB : 0 < B) (hR : 1 ≤ R)
    (zero : ∃ a, ∀ i ∈ I, v a i = 0) (bound : ∀ a i, i ∈ I → |v a i| ≤ B)
    (ub : ∀ a i, i ∈ I → |u a i| ≤ 1)
    {N : ℝ → ℕ} (hN : IntegrableOn (entropyHeight N) (Ioc 0 1)) {m : ℕ} (hm : 1 ≤ m)
    (allNets : EmpiricalCovers I v B N) {K : ℝ} (hK : 0 ≤ K) (w : ℝ)
    (coarse : ∀ S ⊆ I, S.Nonempty → K ≤ Real.sqrt S.card → ∀ t ∈ Ioc (0:ℝ) 1, w < t →
      HasNet (distSq S v) ((B*Real.sqrt S.card*t)^2) m) :
    ∃ e : ι → Bool, ∀ a, |∑ i ∈ I, (if e i then (1:ℝ) else -1)*withAux v u (B*R) a i| ≤
      8*(4*stageConstant C)*B*(2*((m:ℝ)+R) + Real.sqrt I.card*J N w + K*J N 1) := by
  classical
  let D := 4*stageConstant C*B
  have hD : 0 ≤ D := by have := stageConstant_ge_one hC; dsimp [D]; positivity
  let V := fun k : ℕ => 8*D*(((m:ℝ)+R)*coarsePotential k + Real.sqrt k*J N w
    + min (Real.sqrt k) K * J N 1)
  have hm' : 0 ≤ ((m:ℝ)+R) := add_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hR)
  have j := entropy_nonneg N w
  have j1 := entropy_nonneg N 1
  have step (S : Finset ι) (hs : S ⊆ I) (hn : S.Nonempty) : ∃ T ⊆ S, T.card < S.card ∧
      ∃ e : ι → Bool, ∀ f ∈ range (withAux v u (B*R)), |∑ i ∈ S \ T, (if e i then (1:ℝ) else -1)*f i|
        ≤ V S.card - V T.card := by
    let wS := if K ≤ Real.sqrt S.card then w else 1
    have net (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) (ht' : wS < t) :
        HasNet (distSq S v) ((B*Real.sqrt S.card*t)^2) m := by
      by_cases large : K ≤ Real.sqrt S.card
      · exact coarse S hs hn large t ht (by simpa [wS,large] using ht')
      · exact False.elim (not_lt_of_ge ht.2 (by simpa [wS,large] using ht'))
    obtain ⟨z,hz⟩ := zero
    obtain ⟨T,hr,shrink,e,h⟩ := withAux_step S hn v u pc hC hB hR
      ⟨z,fun i hi => hz i (hs hi)⟩ (fun a i hi => bound a i (hs hi)) (fun a i hi => ub a i (hs hi)) hN hm (allNets S hs hn) wS net
    have le := Finset.card_le_card hr
    have lt : T.card < S.card := by have := hn.card_pos; omega
    obtain ⟨co,fine⟩ := stage_potential hn.card_pos shrink
    have grow := Real.sqrt_le_sqrt (Nat.cast_le.mpr le : (T.card:ℝ) ≤ S.card)
    have gmin := min_le_min_right K grow
    have c := mul_le_mul_of_nonneg_left co hm'
    have f := mul_le_mul_of_nonneg_right fine j
    have f1 := mul_le_mul_of_nonneg_right fine j1
    have p : J N wS*Real.sqrt S.card ≤
        8*((Real.sqrt S.card-Real.sqrt T.card)*J N w +
        (min (Real.sqrt S.card) K - min (Real.sqrt T.card) K)*J N 1) := by
      by_cases large : K ≤ Real.sqrt S.card
      · simp only [wS,ite_eq_left large]
        linarith [mul_nonneg (sub_nonneg.mpr gmin) j1]
      · rw [min_eq_left (le_of_not_ge large),min_eq_left (grow.trans (le_of_not_ge large))]
        simp only [wS,ite_eq_right large]
        linarith [mul_nonneg (sub_nonneg.mpr grow) j]
    refine ⟨T,hr,lt,e,?_⟩
    rintro _ ⟨a,rfl⟩
    refine (h a).trans ?_
    change D*_ ≤ 8*D*_ - 8*D*_
    rw [show ((m:ℝ)+R)/Real.sqrt S.card = ((m:ℝ)+R)*(1/Real.sqrt S.card) by ring]
    have est := mul_le_mul_of_nonneg_left (add_le_add c p) hD
    linarith only [est]
  have base : 0 ≤ V 0 := by simp [V,coarsePotential,min_eq_left hK]
  obtain ⟨e,he⟩ := complete_coloring (range (withAux v u (B*R))) I V base step
  refine ⟨e,fun a => (he _ ⟨a,rfl⟩).trans ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left (potential_le_two I.card) hm'
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right (Real.sqrt I.card) K) j1
  have h := mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right h₁ (Real.sqrt I.card * J N w)) h₂)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hD)
  dsimp only [V,D] at h ⊢
  linarith only [h]

end

end SomeBounds.Discrepancy
