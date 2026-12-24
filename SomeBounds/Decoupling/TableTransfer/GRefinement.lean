import SomeBounds.Decoupling.TableTransfer.GTranslate

/-!
# The two perturbation estimates give each refinement of a finite family
-/

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Contraction
open GaussianMeasure GaussianLipConcen

variable {X : Type*} [AddCommGroup X] {n m : ℕ} {L q U : ℝ}
variable (A : Model X n L) {x : Fin m → X} {g : Point n → ℝ} {a d s : ℝ}

theorem refinement (hl : 1 ≤ L) (hq : 0 < q) (hu : 0 < U) (hs : 0 < s)
    (hnoise : Noise A q U s) (hm : 0 < m) (hd : 0 < d)
    (hr : Region A x a d) (hg : Maximum A x g) :
    TwoCovers (avg g) d (L*q/s) (L*a) (Family A q U s) := by
  obtain ⟨b,Q,P,u,hQ,he,ht,hmeas,hmeas',hi,hsym,hmean,hres⟩ := hnoise
  let V := firstFamily A P (s*U) x
  let W := secondFamily A P (s*U) (s^2*U/q) x
  have ha (t) : MeasurableSet (V t) := measurableSet_lt (hmeas _) measurable_const
  have hb (y) (j : near V y) : MeasurableSet (W y j) :=
    measurableSet_lt (hmeas' _) measurable_const
  have hp (t) : Fits (Fin b) Q (V t) := by
    refine ⟨u (x t),fun z => A.a (P z),s*U/2,he _ (hr.1 t),by positivity,
      by simpa using hmeas 0,hi,fun z => A.pos _,hsym,by linarith only [hmean],?_⟩
    intro z hz
    change A.a (P (z+u (x t)) - x t) < s*U/2
    rw [ht _ (hr.1 t),add_sub_cancel_right]
    exact hz
  have hw (y) (j : near V y) : Fits (Fin b) Q (W y j) := by
    let v := x j.val - x y
    have hv : A.unit v := hr.2.1 _ _
    have hsmall : A.a v ≤ s*U := small_slice A P j.property
    obtain ⟨f,hf,hi',hn,hsym',hbound,hctrl⟩ := hres v hv hsmall
    refine ⟨u v,f,s^2*U/q/4,he _ hv,by positivity,hf,hi',hn,hsym',
      hbound.trans_eq (by ring),?_⟩
    intro z hz
    change A.rho v (P (z+u v)) < s^2*U/q/4
    rw [ht _ hv]
    exact (hctrl z).trans_lt hz
  let i₀ : Fin m := ⟨0,hm⟩
  refine ⟨n,m,b,b,Q,V,W,fun t z => A.f (x t) z - A.f (x i₀) z,
    fun z => g z - A.f (x i₀) z,A.dim,hQ,ha,hp,hb,hw,
    fun t => A.lip _ _ d hd (hr.2.2.2 t i₀), hg.1.sub (A.int _),
    anchor_integral A (x := x) i₀ hg.1,?_,?_⟩
  · intro z
    obtain ⟨i,h⟩ := hg.2.1 z
    exact ⟨i,sub_le_sub h le_rfl⟩
  intro y j
  exact translated A P i₀ hl hq hu hs hr y j (center_in V W y j (hw y j))

end SomeBounds.Decoupling.Contraction
end
