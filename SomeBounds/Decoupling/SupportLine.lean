import SomeBounds.Decoupling.Majorize

/-! Pass to the actual norms, including the two axes. -/
noncomputable section
open Real Set Filter Topology
open scoped RealInnerProductSpace

namespace SomeBounds.Decoupling.Burkholder

variable {p : ℝ} {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] (x h : E) (y k : F)

omit [InnerProductSpace ℝ E] in
lemma tendsto_radius : Tendsto (fun ε ↦ radius ε x) (𝓝[>] 0) (𝓝 ‖x‖) := by
  have hc : Continuous (fun ε ↦ radius ε x) := by unfold radius; fun_prop
  simpa only [radius, zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq (norm_nonneg x)] using
    (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

lemma tendsto_velocity :
    Tendsto (fun ε ↦ velocity ε x h) (𝓝[>] 0) (𝓝 (⟪x,h⟫/‖x‖)) := by
  by_cases hx : x = 0
  · simp [hx,velocity]
  exact tendsto_const_nhds.div (tendsto_radius x) (norm_ne_zero_iff.mpr hx)

lemma potential_cont (hp : 1 < p) :
    Continuous (fun z : ℝ × ℝ ↦ potential p z.1 z.2) := by
  unfold potential
  exact (continuous_snd.sub (continuous_const.mul continuous_fst)).mul
    ((continuous_fst.add continuous_snd).rpow_const fun _ ↦ .inr (sub_pos.mpr hp).le)

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] in
lemma tendsto_potential (hp : 1 < p) :
    Tendsto (fun ε ↦ potential p (radius ε x) (radius ε y)) (𝓝[>] 0)
      (𝓝 (potential p ‖x‖ ‖y‖)) :=
  ((tendsto_radius y).sub (tendsto_const_nhds.mul (tendsto_radius x))).mul
    (((tendsto_radius x).add (tendsto_radius y)).rpow_const (.inr (sub_pos.mpr hp).le))

lemma limit_support (hp : 1 < p) (hk : ‖k‖ ≤ ‖h‖) :
    potential p ‖x+h‖ ‖y+k‖ ≤ potential p ‖x‖ ‖y‖ + factor p *
    slope p (orient p) (‖x‖+‖y‖) (⟪x,h⟫-⟪y,k⟫) (pick p (⟪x,h⟫/‖x‖) (⟪y,k⟫/‖y‖)) := by
  rcases (add_nonneg (norm_nonneg x) (norm_nonneg y)).eq_or_lt with he|hs
  · have hx : x = 0 := norm_eq_zero.mp (by linarith [norm_nonneg x,norm_nonneg y])
    have hy : y = 0 := norm_eq_zero.mp (by linarith [norm_nonneg x,norm_nonneg y])
    have hh := hk.trans (le_mul_of_one_le_left (norm_nonneg h) (ratio_ge hp))
    simp only [hx,hy,zero_add,inner_zero_left,norm_zero,zero_div,pick,ite_self,
      potential,slope,mul_zero,sub_self,zero_mul,add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) (by positivity)
  have hs' := (tendsto_radius x).add (tendsto_radius y)
  have hv : Tendsto (fun ε ↦ pick p (velocity ε x h) (velocity ε y k)) (𝓝[>] 0)
      (𝓝 (pick p (⟪x,h⟫/‖x‖) (⟪y,k⟫/‖y‖))) := by
    unfold pick
    split
    · exact tendsto_velocity y k
    · exact tendsto_velocity x h
  have hL : Tendsto (fun ε ↦ slope p (orient p) (radius ε x + radius ε y) (⟪x,h⟫ - ⟪y,k⟫)
      (pick p (velocity ε x h) (velocity ε y k))) (𝓝[>] 0)
      (𝓝 (slope p (orient p) (‖x‖+‖y‖) (⟪x,h⟫-⟪y,k⟫)
        (pick p (⟪x,h⟫/‖x‖) (⟪y,k⟫/‖y‖)))) := by
    unfold slope
    exact ((hs'.rpow_const (.inl hs.ne')).neg.mul tendsto_const_nhds).sub
      ((tendsto_const_nhds.mul (hs'.rpow_const (.inl hs.ne'))).mul hv)
  exact le_of_tendsto_of_tendsto (tendsto_potential (x+h) (y+k) hp)
    ((tendsto_potential x y hp).add (tendsto_const_nhds.mul hL))
    (eventually_mem_nhdsWithin.mono fun _ he ↦ smooth_support x h y k hp he hk)

def extra (p a b : ℝ) := orient p * (p-2) / (p-1) * (a+b)^(p-1)

def leftWeight (p a b : ℝ) := factor p * (-(a+b)^(p-2) -
    if 2 ≤ p then 0 else extra p a b / a)

def rightWeight (p a b : ℝ) := factor p * ((a+b)^(p-2) -
    if 2 ≤ p then extra p a b / b else 0)

/-- A pair of supporting vectors depending only on the two current values. -/
theorem increment (hp : 1 < p) (hk : ‖k‖ ≤ ‖h‖) :
    potential p ‖x+h‖ ‖y+k‖ ≤ potential p ‖x‖ ‖y‖ +
      ⟪leftWeight p ‖x‖ ‖y‖ • x, h⟫ + ⟪rightWeight p ‖x‖ ‖y‖ • y,k⟫ := by
  refine (limit_support x h y k hp hk).trans_eq ?_
  rw [real_inner_smul_left, real_inner_smul_left]
  unfold leftWeight rightWeight extra slope pick
  split <;> ring

end SomeBounds.Decoupling.Burkholder
end
