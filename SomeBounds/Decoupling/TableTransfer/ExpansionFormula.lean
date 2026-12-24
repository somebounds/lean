import SomeBounds.Decoupling.TableTransfer.ExpansionBase
import SomeBounds.Decoupling.ConvexContraction
import SomeBounds.Concentration.LqEfronStein
import SomeBounds.Decoupling.ArrayMoment
import SomeBounds.Decoupling.FiniteTail

-- CellMass.lean

/-!
# Cell averages under a product law

Code each observation by a finite cell. A cell of zero probability
receives value zero. For every cell the weighted value recovers the
integral of the original kernel on the cell.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.FiniteCells

variable {D S C E : Type*} [Fintype D] [Fintype C] [MeasurableSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {P : D → Measure S} [∀ j, IsProbabilityMeasure (P j)]
  {q : D → S → C} {h : (D → S) → E}

def code (q : D → S → C) (x : D → S) (j : D) := q j (x j)

def cell (q : D → S → C) (z : D → C) := {x | code q x = z}

def partitioned (q : D → S → C) := ∀ j c, MeasurableSet (q j ⁻¹' {c})

omit [Fintype D] [Fintype C] [MeasurableSpace S] in
lemma rectangle (q : D → S → C) (z : D → C) :
    cell q z = Set.univ.pi (fun j => q j ⁻¹' {z j}) := by
  ext x
  simp only [cell,code,Set.mem_ofPred_eq,funext_iff,Set.mem_univ_pi,Set.mem_preimage,
    Set.mem_singleton_iff]

omit [Fintype C] in
lemma cell_meas (hq : partitioned q) (z : D → C) : MeasurableSet (cell q z) := by
  rw [rectangle]
  exact MeasurableSet.univ_pi (fun j => hq j _)

def mass (P : D → Measure S) (q : D → S → C) (j : D) (c : C) :=
  (P j).real (q j ⁻¹' {c})

omit [Fintype D] [Fintype C] [∀ j, IsProbabilityMeasure (P j)] in
lemma mass_nn (P : D → Measure S) (q : D → S → C) (j : D) (c : C) :
    0 ≤ mass P q j c := measureReal_nonneg

omit [Fintype D] in
lemma mass_total (P : D → Measure S) [∀ j, IsProbabilityMeasure (P j)]
    (hq : partitioned q) (j : D) : ∑ c, mass P q j c = 1 := by
  have he : (⋃ c, q j ⁻¹' {c}) = Set.univ := by ext x; simp
  have hd : Pairwise (fun a b => Disjoint (q j ⁻¹' {a}) (q j ⁻¹' {b})) := by
    intro a b hab
    refine Set.disjoint_left.mpr fun x hx hy => hab ?_
    exact (show q j x = a from hx).symm.trans hy
  unfold mass
  rw [← measureReal_iUnion_fintype hd (hq j),he,probReal_univ]

omit [Fintype C] [∀ j, IsProbabilityMeasure (P j)] in
lemma cell_mass (P : D → Measure S) [∀ j, IsProbabilityMeasure (P j)]
    (q : D → S → C) (z : D → C) :
    (Measure.pi P).real (cell q z) = ∏ j, mass P q j (z j) := by
  simp only [Measure.real,rectangle,Measure.pi_pi,ENNReal.toReal_prod,mass]

def average (P : D → Measure S) (q : D → S → C) (h : (D → S) → E) (z : D → C) :=
  ((Measure.pi P).real (cell q z))⁻¹ • ∫ x in cell q z, h x ∂Measure.pi P

omit [Fintype C] [CompleteSpace E] in
lemma weighted (P : D → Measure S) [∀ j, IsProbabilityMeasure (P j)]
    (q : D → S → C) (h : (D → S) → E) (z : D → C) :
    (Measure.pi P).real (cell q z) • average P q h z =
      ∫ x in cell q z, h x ∂Measure.pi P := by
  unfold average
  by_cases hz : (Measure.pi P).real (cell q z) = 0
  · have he := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz
    rw [hz,zero_smul,Measure.restrict_eq_zero.mpr he,integral_zero_measure]
  rw [smul_smul,mul_inv_cancel₀ hz,one_smul]

end SomeBounds.Decoupling.FiniteCells
end

-- CellTable.lean

/-!
# Centering the finite table at every choice of other cells

When testing centering in coordinate j, fix only the cells in the
other coordinates. Replacing coordinate j then preserves the event.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.FiniteCells

variable {D S C E : Type*} [Fintype D] [Fintype C] [MeasurableSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {P : D → Measure S} [∀ j, IsProbabilityMeasure (P j)]
  {q : D → S → C} {h : (D → S) → E}

def centered (P : D → Measure S) (h : (D → S) → E) :=
  ∀ j, ∀ᵐ x ∂Measure.pi P, (∫ s, h (Function.update x j s) ∂P j) = 0

lemma replace_law (P : D → Measure S) [∀ j, IsProbabilityMeasure (P j)] (j : D) :
    MeasurePreserving (fun z : (D → S) × (D → S) => Function.update z.1 j (z.2 j))
      ((Measure.pi P).prod (Measure.pi P)) (Measure.pi P) := by
  let u := fun k : D => fun z : S × S => if k = j then z.2 else z.1
  have hm (k : D) : MeasurePreserving (u k) ((P k).prod (P k)) (P k) := by
    by_cases hk : k = j
    · simp only [u,ite_eq_left hk]
      exact measurePreserving_snd
    simp only [u,ite_eq_right hk]
    exact measurePreserving_fst
  have he : (fun z : (D → S) × (D → S) => Function.update z.1 j (z.2 j)) =
      (fun z k => u k (z.1 k,z.2 k)) := by
    funext z k
    by_cases hk : k = j <;> simp [u,hk]
  rw [he]
  exact (measurePreserving_pi _ _ hm).comp (measurePreserving_arrowProdEquivProdArrow S S D P P).symm

omit [Fintype D] in
lemma update_meas (x : D → S) (j : D) : Measurable (Function.update x j) := by
  apply Measurable.of_eval
  intro k
  by_cases hk : k = j
  · subst k
    simp only [Function.update_self]
    exact measurable_id
  simp only [Function.update_of_ne hk]
  exact measurable_const

omit [CompleteSpace E] in
lemma test_zero (hh : StronglyMeasurable h) (hi : Integrable h (Measure.pi P))
    (hc : centered P h) (j : D) {A : Set (D → S)} (ha : MeasurableSet A)
    (he : ∀ x t, Function.update x j t ∈ A ↔ x ∈ A) :
    (∫ x in A, h x ∂Measure.pi P) = 0 := by
  let F := A.indicator h
  have hf : Integrable F (Measure.pi P) := hi.indicator ha
  have hu := replace_law P j
  have hr := integral_prod _ (hu.integrable_comp_of_integrable hf)
  rw [← integral_indicator ha]
  have hmap := integral_map hu.measurable.aemeasurable
    (f := F) (hu.map_eq.symm ▸ hf.aestronglyMeasurable)
  rw [hu.map_eq] at hmap
  refine hmap.trans (hr.trans (integral_eq_zero_of_ae ?_))
  filter_upwards [hc j] with x hx
  have hm : StronglyMeasurable (fun t => h (Function.update x j t)) :=
    hh.comp_measurable (update_meas x j)
  have hv := measurePreserving_eval P j
  have hw := integral_map (μ := Measure.pi P) hv.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hv.map_eq,hx] at hw
  change (∫ y, F (Function.update x j (y j)) ∂Measure.pi P) = 0
  by_cases hA : x ∈ A
  · simpa only [F,Set.indicator,he,ite_eq_left hA] using hw.symm
  simp only [F,Set.indicator,he,ite_eq_right hA,integral_zero]

def outside (q : D → S → C) (j : D) (z : D → C) :=
  ⋃ c : C, cell q (Function.update z j c)

omit [Fintype C] [Fintype D] [MeasurableSpace S] in
lemma mem_outside (q : D → S → C) (j : D) (z : D → C) (x : D → S) :
    x ∈ outside q j z ↔ ∀ k, k ≠ j → code q x k = z k := by
  rw [outside,Set.mem_iUnion]
  constructor
  · rintro ⟨c,hc⟩ k hk
    have he : code q x = Function.update z j c := hc
    simp [he,hk]
  intro hx
  refine ⟨code q x j,show code q x = _ from ?_⟩
  funext k
  by_cases hk : k = j <;> simp [hk,hx]

omit [CompleteSpace E] in
lemma split_zero (hq : partitioned q) (hh : StronglyMeasurable h)
    (hi : Integrable h (Measure.pi P)) (hc : centered P h) (j : D) (z : D → C) :
    (∑ c : C, ∫ x in cell q (Function.update z j c), h x ∂Measure.pi P) = 0 := by
  have hd : Pairwise (fun a b => Disjoint (cell q (Function.update z j a))
      (cell q (Function.update z j b))) := by
    intro a b hab
    refine Set.disjoint_left.mpr fun x hx hy => hab ?_
    change code q x = Function.update z j a at hx
    change code q x = Function.update z j b at hy
    simpa using congrFun (hx.symm.trans hy) j
  have hm (c : C) := cell_meas hq (Function.update z j c)
  rw [← integral_iUnion_fintype hm hd (fun _ => hi.integrableOn)]
  refine test_zero hh hi hc j (MeasurableSet.iUnion hm) ?_
  intro x t
  change Function.update x j t ∈ outside q j z ↔ x ∈ outside q j z
  rw [mem_outside,mem_outside]
  exact forall_congr' fun k => forall_congr' fun hk => by simp [code,hk]

def rest (P : D → Measure S) (q : D → S → C) (j : D) (z : D → C) :=
  ∏ k ∈ univ.erase j, mass P q k (z k)

omit [Fintype C] in
lemma split_mass (P : D → Measure S) [∀ j, IsProbabilityMeasure (P j)]
    (q : D → S → C) (j : D) (z : D → C) (c : C) :
    (Measure.pi P).real (cell q (Function.update z j c)) =
      rest P q j z * mass P q j c := by
  rw [cell_mass,← mul_prod_erase _ _ (mem_univ j),Function.update_self,mul_comm]
  refine congrArg (· * mass P q j c) ?_
  exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (mem_erase.mp hk).1]

omit [CompleteSpace E] in
theorem average_centered (hq : partitioned q) (hh : StronglyMeasurable h)
    (hi : Integrable h (Measure.pi P)) (hc : centered P h) (j : D) (z : D → C) :
    (∑ c, mass P q j c • average P q h (Function.update z j c)) = 0 := by
  by_cases hr : rest P q j z = 0
  · refine sum_eq_zero fun c _ => ?_
    rw [average,split_mass,hr,zero_mul,inv_zero,zero_smul,smul_zero]
  refine (smul_eq_zero.mp (show rest P q j z •
    (∑ c, mass P q j c • average P q h (Function.update z j c)) = 0 from ?_)).resolve_left hr
  rw [smul_sum]
  refine Eq.trans ?_ (split_zero hq hh hi hc j z)
  exact sum_congr rfl fun c _ => by rw [smul_smul,← split_mass,weighted]

end SomeBounds.Decoupling.FiniteCells
end

-- CellArrays.lean

/-!
# Apply the finite Banach theorem to arbitrary laws averaged on cells

Both the observations and the coding map can depend on slot and
label. For every tuple of labels we average the corresponding kernel
with respect to its own product law.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.FiniteCells

variable {D S C E : Type*} [Fintype D] [Fintype C] [MeasurableSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : D → Measure S} [∀ j, IsProbabilityMeasure (P j)]
  {q : D → S → C} {h : (D → S) → E}

variable {L : Type*} {n : ℕ} {p : ℝ}

def laws (ν : D → L → Measure S) (i : D → L) := fun j => ν j (i j)

def maps (u : D → L → S → C) (i : D → L) := fun j => u j (i j)

def table (ν : D → L → Measure S) (u : D → L → S → C)
    (g : (D → L) → (D → S) → E) : BanachMoments.ArraySpace D L C E :=
  fun z => average (laws ν (Prod.fst ∘ z)) (maps u (Prod.fst ∘ z))
    (g (Prod.fst ∘ z)) (Prod.snd ∘ z)

structure Input (ν : D → L → Measure S) (u : D → L → S → C)
    (g : (D → L) → (D → S) → E) : Prop where
  cells : ∀ j i c, MeasurableSet (u j i ⁻¹' {c})
  meas : ∀ i, StronglyMeasurable (g i)
  int : ∀ i, Integrable (g i) (Measure.pi (laws ν i))
  zero : ∀ i, centered (laws ν i) (g i)

variable {ν : D → L → Measure S} [∀ j i, IsProbabilityMeasure (ν j i)]
  {u : D → L → S → C} {g : (D → L) → (D → S) → E}

def weights (H : Input ν u g) : BanachMoments.Marginals D L C where
  mass j i c := (ν j i).real (u j i ⁻¹' {c})
  pos _ _ _ := measureReal_nonneg
  total j i := mass_total (fun _ : D => ν j i)
    (q := fun _ => u j i) (fun _ c => H.cells j i c) j

lemma table_centered (H : Input ν u g) (j : D) (i : L) (z : D → L × C) :
    (∑ c, (weights H).mass j i c • table ν u g (Function.update z j (i,c))) = 0 := by
  let a := Function.update (Prod.fst ∘ z) j i
  have hp : ∀ k, IsProbabilityMeasure (laws ν a k) := fun k => inferInstanceAs
    (IsProbabilityMeasure (ν k (a k)))
  have hq : partitioned (maps u a) := fun k c => H.cells k (a k) c
  refine Eq.trans ?_ (average_centered hq (H.meas a) (H.int a) (H.zero a) j (Prod.snd ∘ z))
  refine sum_congr rfl fun c _ => ?_
  have h1 : Prod.fst ∘ Function.update z j (i,c) = a := by
    funext k
    by_cases hk : k = j <;> simp [a,hk]
  have h2 : Prod.snd ∘ Function.update z j (i,c) = Function.update (Prod.snd ∘ z) j c := by
    funext k
    by_cases hk : k = j <;> simp [hk]
  rw [table,h1,h2]
  congr 1
  change _ = (ν j (a j)).real (u j (a j) ⁻¹' {c})
  simp [a,weights]

end SomeBounds.Decoupling.FiniteCells
end

-- CellApply.lean

/-!
# Moment and tail bounds for the finite cell averages

Use the finite theorem directly with the original centering assumption
on almost every section of each kernel.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.FiniteCells

variable {D S C E : Type*} [Fintype D] [Fintype C] [MeasurableSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : D → Measure S} [∀ j, IsProbabilityMeasure (P j)]
  {q : D → S → C} {h : (D → S) → E}

variable {n : ℕ} {p : ℝ} {ν : D → Fin n → Measure S}
  [∀ j i, IsProbabilityMeasure (ν j i)]
  {u : D → Fin n → S → C} {g : (D → Fin n) → (D → S) → E}

theorem cell_moment (H : Input ν u g) (ds : List D) (hd : ds.Nodup) (hp : 2 ≤ p)
    (z : D → Fin n × C) :
    let rs := ds.map ((weights H).row (E := E))
    BanachMoments.average rs (fun f => ‖f z‖^p) (table ν u g) ≤
      ((1024:ℝ)^p)^ds.length * BanachMoments.expand p rs
        ((normSeminorm ℝ E).comp (LinearMap.proj z)) (table ν u g) :=
  BanachMoments.finite_moment (weights H) ds hd hp (table ν u g)
    (fun j _ => table_centered H j) z

theorem cell_tail (H : Input ν u g) (ds : List D) (hd : ds.Nodup) (hp : 2 ≤ p)
    (z : D → Fin n × C) :
    let rs := ds.map ((weights H).row (E := E))
    let b := ((1024:ℝ)^p)^ds.length * BanachMoments.expand p rs
      ((normSeminorm ℝ E).comp (LinearMap.proj z)) (table ν u g)
    BanachMoments.average rs (fun f => if Real.exp 1 * b ^ p⁻¹ < ‖f z‖ then 1 else 0)
      (table ν u g) ≤ Real.exp (-p) :=
  BanachMoments.finite_tail (weights H) ds hd hp (table ν u g)
    (fun j _ => table_centered H j) z

end SomeBounds.Decoupling.FiniteCells
end

-- CellTests.lean

/-!
# A common finite partition of the observation space

A finite list of yes-or-no questions can be used for every marginal
at once. Increasing that list refines the cells. The events determined
by finite lists form a ring generating the entire product sigma field.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.FiniteCells

variable {D S C E : Type*} [Fintype D] [Fintype C] [MeasurableSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {P : D → Measure S} [∀ j, IsProbabilityMeasure (P j)]
  {q : D → S → C} {h : (D → S) → E}

abbrev Questions (S : Type*) [MeasurableSpace S] := Finset {s : Set S // MeasurableSet s}

abbrev Answers (A : Questions S) := ↥A → Bool

def ask (D : Type*) (A : Questions S) (_ : D) (x : S) : Answers A :=
  fun a => decide (x ∈ a.val.val)

omit [Fintype D] in
lemma ask_cells (D : Type*) (A : Questions S) : partitioned (ask D A) := by
  intro j c
  have hm : Measurable (ask D A j) := by
    refine Measurable.of_eval fun a => measurable_to_countable' fun b => ?_
    cases b
    · have he : (fun x => ask D A j x a) ⁻¹' {false} = a.val.valᶜ := by
        ext x
        simp [ask]
      rw [he]
      exact a.val.property.compl
    · have he : (fun x => ask D A j x a) ⁻¹' {true} = a.val.val := by
        ext x
        simp [ask]
      rw [he]
      exact a.val.property
  exact hm (measurableSet_singleton _)

abbrev grid (D : Type*) (A : Questions S) : MeasurableSpace (D → S) :=
  MeasurableSpace.comap (code (ask D A)) ⊤

lemma grid_le (D : Type*) [Fintype D] (A : Questions S) :
    grid D A ≤ (inferInstance : MeasurableSpace (D → S)) := by
  let : MeasurableSpace (D → Answers A) := ⊤
  have hm : @Measurable (D → S) (D → Answers A) _ ⊤ (code (ask D A)) :=
    measurable_to_countable' (fun z => cell_meas (ask_cells D A) z)
  exact hm.comap_le

omit [Fintype D] in
lemma grid_mono (D : Type*) {A B : Questions S} (h : A ⊆ B) : grid D A ≤ grid D B := by
  let r := fun (x : D → Answers B) j (a : ↥A) => x j ⟨a.val,h a.property⟩
  rintro _ ⟨s,_,rfl⟩
  exact ⟨r ⁻¹' s, trivial,rfl⟩

def events (D S : Type*) [MeasurableSpace S] : Set (Set (D → S)) :=
  {s | ∃ A : Questions S, MeasurableSet[grid D A] s}

lemma events_ring (D S : Type*) [MeasurableSpace S] : IsSetRing (events D S) := by
  constructor
  · exact ⟨∅,∅,trivial,rfl⟩
  · rintro s t ⟨A,ha⟩ ⟨B,hb⟩
    refine ⟨A ∪ B,?_⟩
    exact (grid_mono D subset_union_left s ha).union (grid_mono D subset_union_right t hb)
  · rintro s t ⟨A,ha⟩ ⟨B,hb⟩
    refine ⟨A ∪ B,?_⟩
    exact (grid_mono D subset_union_left s ha).diff (grid_mono D subset_union_right t hb)

lemma generates (D S : Type*) [Fintype D] [MeasurableSpace S] :
    (inferInstance : MeasurableSpace (D → S)) = MeasurableSpace.generateFrom (events D S) := by
  apply le_antisymm
  · change MeasurableSpace.pi ≤ _
    rw [MeasurableSpace.pi_eq_generateFrom_projections]
    apply MeasurableSpace.generateFrom_mono
    rintro _ ⟨j,s,hs,rfl⟩
    let a : {t : Set S // MeasurableSet t} := ⟨s,hs⟩
    let A : Questions S := {a}
    let v : ↥A := ⟨a,mem_singleton_self _⟩
    refine ⟨A,{x | x j v = true},trivial,?_⟩
    ext x
    simp [code,ask,v,a]
  apply MeasurableSpace.generateFrom_le
  rintro s ⟨A,ha⟩
  exact grid_le D A s ha

open scoped symmDiff

lemma approx_set {M : Measure (D → S)} [IsFiniteMeasure M] {s : Set (D → S)}
    (hs : MeasurableSet s) {δ : ℝ≥0∞} (hd : 0 < δ) :
    ∃ A : Questions S, ∃ t, MeasurableSet[grid D A] t ∧ M (t ∆ s) < δ := by
  have hc : ∃ U : Set (Set (D → S)), U.Countable ∧ U ⊆ events D S ∧ M (⋃₀ U)ᶜ = 0 :=
    ⟨{Set.univ},Set.countable_singleton _,Set.singleton_subset_iff.mpr
      ⟨∅,Set.univ,trivial,rfl⟩,by simp⟩
  obtain ⟨t,⟨A,ht⟩,he⟩ :=
    exists_measure_symmDiff_lt_of_generateFrom_isSetRing (events_ring D S) hc (generates D S) hs hd
  exact ⟨A,t,ht,he⟩

end SomeBounds.Decoupling.FiniteCells
end

-- CellDense.lean

/-!
# Approximate a Banach-valued kernel by a finite table

First approximate the set underlying an indicator by a union of cells.
The class of functions determined by finitely many questions is closed
under addition. Density of simple functions gives the general case.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.FiniteCells

variable {D S C E : Type*} [Fintype D] [Fintype C] [MeasurableSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {P : D → Measure S} [∀ j, IsProbabilityMeasure (P j)]
  {q : D → S → C} {h : (D → S) → E}

open scoped symmDiff ProbabilityTheory
variable {M : Measure (D → S)} [IsFiniteMeasure M] {p : ℝ≥0∞}

def simpleTable (M : Measure (D → S)) (g : (D → S) → E) :=
  Integrable g M ∧ ∃ A : Questions S, StronglyMeasurable[grid D A] g

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma approx_indicator (hp : p ≠ 0) (hu : p ≠ ∞) (c : E) {s : Set (D → S)}
    (hs : MeasurableSet s) {ε : ℝ≥0∞} (he : ε ≠ 0) :
    ∃ g : (D → S) → E, eLpNorm (g - s.indicator fun _ => c) p M ≤ ε ∧ simpleTable M g := by
  let a := ‖c‖ₑ + 1
  have ha : a ≠ 0 := by unfold a; positivity
  have ht : a ≠ ∞ := by unfold a; finiteness
  have hr := ENNReal.toReal_pos hp hu
  have hd := ENNReal.rpow_pos_of_nonneg (ENNReal.div_pos he ht) hr.le
  obtain ⟨A,t,hm,hh⟩ := approx_set (M := M) hs hd
  have hm' := grid_le D A t hm
  refine ⟨t.indicator (fun _ => c),?_,(integrable_const c).indicator hm',
    A,stronglyMeasurable_const.indicator hm⟩
  rw [eLpNorm_indicator_sub_indicator _ hm'.nullMeasurableSet hs.nullMeasurableSet,
    eLpNorm_indicator_const (hm'.symmDiff hs).nullMeasurableSet hp hu,one_div]
  have hb := ENNReal.rpow_le_rpow hh.le (inv_pos.mpr hr).le
  rw [ENNReal.rpow_rpow_inv hr.ne'] at hb
  refine (mul_le_mul_right hb _).trans ?_
  exact (mul_le_mul_left (show ‖c‖ₑ ≤ a from le_add_of_nonneg_right bot_le) _).trans_eq
    (ENNReal.mul_div_cancel ha ht)

omit [NormedSpace ℝ E] [CompleteSpace E] [Fintype D] [IsFiniteMeasure M] in
lemma simpleTable.plus {f g : (D → S) → E} (hf : simpleTable M f) (hg : simpleTable M g) :
    simpleTable M (f+g) := by
  obtain ⟨hi,A,ha⟩ := hf
  obtain ⟨hj,B,hb⟩ := hg
  refine ⟨hi.add hj,A ∪ B,?_⟩
  exact (ha.mono (grid_mono D subset_union_left)).add (hb.mono (grid_mono D subset_union_right))

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem dense_tables (hf : MemLp h p M) (hp : p ≠ 0) (hu : p ≠ ∞)
    {ε : ℝ≥0∞} (he : ε ≠ 0) :
    ∃ g : (D → S) → E, eLpNorm (h - g) p M ≤ ε ∧ simpleTable M g := by
  exact MemLp.induction_dense hu (simpleTable M)
    (fun c _ hs _ _ hε => approx_indicator hp hu c hs hε)
    (fun _ _ h1 h2 => h1.plus h2) hf he

lemma projection_error (A : Questions S) (hp : 1 ≤ p) (hf : Integrable h M)
    {g : (D → S) → E} (hi : Integrable g M) (hg : StronglyMeasurable[grid D A] g) :
    eLpNorm (h - M[h|grid D A]) p M ≤ eLpNorm (h - g) p M + eLpNorm (h - g) p M := by
  have ht := condExp_sub hf hi (grid D A)
  rw [condExp_of_stronglyMeasurable (grid_le D A) hg hi] at ht
  have hb := eLpNorm_condExp_le_eLpNorm (m := grid D A) (μ := M) (h - g) hp
  rw [eLpNorm_congr_ae ht] at hb
  rw [show h - M[h|grid D A] = (h - g) - (M[h|grid D A] - g) by abel]
  exact (eLpNorm_sub_le hp).trans (add_le_add le_rfl hb)

theorem grid_approx (hf : MemLp h p M) (hp : 1 ≤ p) (hu : p ≠ ∞)
    {ε : ℝ≥0∞} (he : ε ≠ 0) :
    ∃ A : Questions S, ∀ B : Questions S, A ⊆ B →
      eLpNorm (h - M[h|grid D B]) p M ≤ ε := by
  obtain ⟨g,hg,hi,A,ha⟩ := dense_tables hf (zero_lt_one.trans_le hp).ne' hu (ENNReal.half_pos he).ne'
  refine ⟨A,fun B hab => ?_⟩
  refine (projection_error B hp (hf.integrable hp) hi (ha.mono (grid_mono D hab))).trans ?_
  exact (add_le_add hg hg).trans_eq (ENNReal.add_halves ε)

end SomeBounds.Decoupling.FiniteCells
end

-- CellConditional.lean

/-!
# Reading a table of cell averages is conditional expectation

On every cell the integral is the original integral. Every event
determined by the coded observations is a disjoint union of cells.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.FiniteCells

variable {D S C E : Type*} [Fintype D] [Fintype C] [MeasurableSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {P : D → Measure S} [∀ j, IsProbabilityMeasure (P j)]
  {q : D → S → C} {h : (D → S) → E}

open scoped ProbabilityTheory

def read (q : D → S → C) (v : (D → C) → E) := v ∘ code q

omit [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace S] in
lemma read_sum (q : D → S → C) (v : (D → C) → E) :
    read q v = fun x => ∑ z, (cell q z).indicator (fun _ => v z) x := by
  funext x
  rw [sum_eq_single (code q x)]
  · simp [cell,Set.indicator,read]
  · intro z _ hz
    exact Set.indicator_of_notMem (show x ∉ cell q z from fun he => hz (Eq.symm he)) _
  · simp

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma read_integrable (P : D → Measure S) [∀ j, IsProbabilityMeasure (P j)]
    (hq : partitioned q) (v : (D → C) → E) : Integrable (read q v) (Measure.pi P) := by
  rw [read_sum]
  exact integrable_finsetSum _ fun z _ => (integrable_const _).indicator (cell_meas hq z)

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma read_meas (A : Questions S) (v : (D → Answers A) → E) :
    StronglyMeasurable[grid D A] (read (ask D A) v) := by
  rw [read_sum]
  refine Finset.stronglyMeasurable_fun_sum _ fun z _ => stronglyMeasurable_const.indicator ?_
  exact ⟨{z},trivial,rfl⟩

omit [Fintype C] in
lemma read_cell (P : D → Measure S) [∀ j, IsProbabilityMeasure (P j)]
    (hq : partitioned q) (h : (D → S) → E) (z : D → C) :
    (∫ x in cell q z, read q (average P q h) x ∂Measure.pi P) =
      ∫ x in cell q z, h x ∂Measure.pi P := by
  rw [← weighted P q h z,← setIntegral_const]
  refine setIntegral_congr_fun (cell_meas hq z) fun x hx => ?_
  exact congrArg (average P q h) (show code q x = z from hx)

lemma read_eq (hq : partitioned q) (hi : Integrable h (Measure.pi P)) (B : Set (D → C)) :
    (∫ x in code q ⁻¹' B, read q (average P q h) x ∂Measure.pi P) =
      ∫ x in code q ⁻¹' B, h x ∂Measure.pi P := by
  let r := fun z => if z ∈ B then cell q z else ∅
  have hr : code q ⁻¹' B = ⋃ z, r z := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · intro hx
      exact ⟨code q x,by rw [show r (code q x) = cell q (code q x) from ite_eq_left hx]; exact rfl⟩
    rintro ⟨z,hz⟩
    by_cases hb : z ∈ B
    · rw [show r z = cell q z from ite_eq_left hb] at hz
      change code q x ∈ B
      rwa [show code q x = z from hz]
    simp [r,hb] at hz
  have ha (z) : r z ⊆ cell q z := by unfold r; split <;> simp
  have hd : Pairwise (fun y z => Disjoint (r y) (r z)) := by
    intro y z hy
    refine Set.disjoint_left.mpr fun x hx hz => hy ?_
    exact (show code q x = y from ha y hx).symm.trans (ha z hz)
  have hm (z) : MeasurableSet (r z) := by unfold r; split; exact cell_meas hq z; simp
  rw [hr,integral_iUnion_fintype hm hd (fun _ => (read_integrable P hq _).integrableOn),
    integral_iUnion_fintype hm hd (fun _ => hi.integrableOn)]
  refine sum_congr rfl fun z _ => ?_
  unfold r
  split
  · exact read_cell P hq h z
  simp

theorem average_eq (A : Questions S) (hi : Integrable h (Measure.pi P)) :
    read (ask D A) (average P (ask D A) h) =ᵐ[Measure.pi P] (Measure.pi P)[h|grid D A] := by
  refine ae_eq_condExp_of_forall_setIntegral_eq (grid_le D A) hi
    (fun _ _ _ => (read_integrable P (ask_cells D A) _).integrableOn)
    ?_ (read_meas A _).aestronglyMeasurable
  rintro _ ⟨B,_,rfl⟩ _
  exact read_eq (ask_cells D A) hi B

end SomeBounds.Decoupling.FiniteCells
end

-- CellJoint.lean

/-!
# Simultaneous approximation for finitely many product laws

One set of questions suffices for all the kernels, even when every
tuple of labels has its own product law.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.FiniteCells

variable {D S C E : Type*} [Fintype D] [Fintype C] [MeasurableSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {P : D → Measure S} [∀ j, IsProbabilityMeasure (P j)]
  {q : D → S → C} {h : (D → S) → E}

variable {p : ℝ≥0∞}

theorem average_approx (hf : MemLp h p (Measure.pi P)) (hp : 1 ≤ p) (hu : p ≠ ∞)
    {ε : ℝ≥0∞} (he : ε ≠ 0) :
    ∃ A : Questions S, ∀ B : Questions S, A ⊆ B →
      eLpNorm (h - read (ask D B) (average P (ask D B) h)) p (Measure.pi P) ≤ ε := by
  obtain ⟨A,ha⟩ := grid_approx hf hp hu he
  refine ⟨A,fun B hb => ?_⟩
  have ht := (Filter.EventuallyEq.refl (ae (Measure.pi P)) h).sub (average_eq B (hf.integrable hp))
  rw [eLpNorm_congr_ae ht]
  exact ha B hb

variable {I : Type*} [Fintype I]

theorem simultaneous {ν : I → D → Measure S} [∀ i j, IsProbabilityMeasure (ν i j)]
    {g : I → (D → S) → E} (hf : ∀ i, MemLp (g i) p (Measure.pi (ν i)))
    (hp : 1 ≤ p) (hu : p ≠ ∞) {ε : ℝ≥0∞} (he : ε ≠ 0) :
    ∃ A : Questions S, ∀ B : Questions S, A ⊆ B → ∀ i,
      eLpNorm (g i - read (ask D B) (average (ν i) (ask D B) (g i))) p (Measure.pi (ν i)) ≤ ε := by
  choose q hq using fun i => average_approx (hf i) hp hu he
  refine ⟨univ.biUnion q,fun B hb i => hq i B ?_⟩
  exact Subset.trans (subset_biUnion_of_mem q (mem_univ i)) hb

end SomeBounds.Decoupling.FiniteCells
end

-- CellSum.lean

/-!
# Approximate the sum on its original probability space

Each tuple of labels only has to have its stated product law. The
summands can share observations.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.FiniteCells

variable {D S C E : Type*} [Fintype D] [Fintype C] [MeasurableSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {P : D → Measure S} [∀ j, IsProbabilityMeasure (P j)]
  {q : D → S → C} {h : (D → S) → E}

variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω] {Q : Measure Ω}
  {p : ℝ≥0∞} {ν : I → D → Measure S} [∀ i j, IsProbabilityMeasure (ν i j)]
  {g : I → (D → S) → E} {X : I → Ω → D → S}

def coded (ν : I → D → Measure S) (g : I → (D → S) → E)
    (X : I → Ω → D → S) (A : Questions S) :=
  ∑ i, (read (ask D A) (average (ν i) (ask D A) (g i))) ∘ X i

theorem sum_approx (hx : ∀ i, MeasurePreserving (X i) Q (Measure.pi (ν i)))
    (hf : ∀ i, MemLp (g i) p (Measure.pi (ν i)))
    (hp : 1 ≤ p) (hu : p ≠ ∞) {ε : ℝ≥0∞} (he : ε ≠ 0) :
    ∃ A : Questions S, ∀ B : Questions S, A ⊆ B →
      eLpNorm ((∑ i, g i ∘ X i) - coded ν g X B) p Q ≤ ε := by
  let n : ℝ≥0∞ := Fintype.card I + 1
  have hn : n ≠ 0 := by unfold n; positivity
  have ht : n ≠ ∞ := by unfold n; finiteness
  obtain ⟨A,ha⟩ := simultaneous hf hp hu (ENNReal.div_pos he ht).ne'
  refine ⟨A,fun B hb => ?_⟩
  rw [coded,← sum_sub_distrib]
  refine (eLpNorm_sum_le hp).trans ?_
  have sum_le : (∑ _ : I, ε / n) ≤ ε := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact (mul_le_mul_left (show (Fintype.card I : ℝ≥0∞) ≤ n from le_add_of_nonneg_right bot_le) _).trans_eq
      (ENNReal.mul_div_cancel hn ht)
  refine le_trans (sum_le_sum fun i _ => ?_) sum_le
  have hi := read_integrable (ν i) (ask_cells D B) (average (ν i) (ask D B) (g i))
  have hm := (hf i).aestronglyMeasurable.sub hi.aestronglyMeasurable
  exact (eLpNorm_comp_measurePreserving (p := p) hm (hx i)).trans_le (ha B hb i)

theorem pass_bound (hx : ∀ i, MeasurePreserving (X i) Q (Measure.pi (ν i)))
    (hf : ∀ i, MemLp (g i) p (Measure.pi (ν i))) (hp : 1 ≤ p) (hu : p ≠ ∞)
    {L : ℝ≥0∞} (hb : ∀ A, eLpNorm (coded ν g X A) p Q ≤ L) :
    eLpNorm (∑ i, g i ∘ X i) p Q ≤ L := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨A,ha⟩ := sum_approx hx hf hp hu (ε := (ε : ℝ≥0∞)) (by positivity)
  let Z := ∑ i, g i ∘ X i
  have ht := eLpNorm_add_le (f := coded ν g X A) (g := Z - coded ν g X A)
    (μ := Q) hp
  rw [add_comm,sub_add_cancel] at ht
  exact ht.trans (add_le_add (hb A) (ha A (Subset.refl _)))

end SomeBounds.Decoupling.FiniteCells
end

-- SlotAverage.lean

/-!
# The nested average equals a single product average

Draw a whole row at each slot. Given those draws, insert the row
sums in the same order as in the finite Banach theorem.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ExplicitRows
open BanachMoments

variable {D L C V : Type*} [Fintype D] [Fintype L] [Fintype C]
  [AddCommGroup V] [Module ℝ V] {ds : List D} {d : D}

def run (r : D → Row L C V) (X : D → L → C) (v : V) : List D → V
  | [] => v
  | j :: js => (r j).sumMap (X j) (run r X v js)

omit [Fintype D] in
lemma skip (r : D → Row L C V) (X : D → L → C) (v : V)
    (hd : d ∉ ds) (a : L → C) :
    run r (Function.update X d a) v ds = run r X v ds := by
  induction ds with
  | nil => rfl
  | cons j js ih =>
    simp only [List.mem_cons,not_or] at hd
    simp only [run,Function.update_of_ne (Ne.symm hd.1),ih hd.2]

lemma average_total (r : D → Row L C V) (u : D → L → C) (F : V → ℝ) (v : V)
    (hd : ds.Nodup) :
    average (ds.map r) F v = total (fun j => (r j).law) ds u (fun X => F (run r X v ds)) := by
  induction ds generalizing u F with
  | nil => rw [total_nil]; rfl
  | cons d ds ih =>
    obtain ⟨ho,hn⟩ := List.nodup_cons.mp hd
    rw [List.map_cons,BanachMoments.average,total_cons _ _ _ ho]
    rw [average_sum _ (fun a y => (r d).law a * F ((r d).sumMap a y))]
    refine sum_congr rfl fun a _ => ?_
    rw [average_scale _ _ (fun y => F ((r d).sumMap a y)),smul_eq_mul,
      ih (Function.update u d a) _ hn]
    simp only [run,Function.update_self,skip r _ _ ho]

theorem average_full (r : D → Row L C V) (u : D → L → C) (F : V → ℝ) (v : V)
    (hd : ds.Nodup) (hs : ∀ j, j ∈ ds) :
    average (ds.map r) F v = ∑ X, (∏ j, (r j).law (X j)) * F (run r X v ds) := by
  rw [average_total r u F v hd,total_full _ _ _ hs]
  simp only [smul_eq_mul]

end SomeBounds.Decoupling.ExplicitRows
end

-- SlotLabels.lean

/-!
# Insert each row once, then sum over all tuples of labels

The observation used at slot j with label i is X j i. All terms with
that label at that slot read the same entry of X.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ExplicitRows
open BanachMoments

variable {D L C E : Type*} [Fintype D] [Fintype L] [Fintype C]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {ds : List D} {d : D}

def fill (ds : List D) (X : D → L → C) (z : D → L × C) (l : D → L) (j : D) :=
  if j ∈ ds then (l j,X j (l j)) else z j

omit [Fintype D] [Fintype L] [Fintype C] in
lemma fill_update (X : D → L → C) (z : D → L × C) (l : D → L)
    (hd : d ∉ ds) (i : L) :
    fill (d :: ds) X z (Function.update l d i) =
      fill ds X (Function.update z d (i,X d i)) l := by
  funext j
  by_cases hj : j = d
  · subst j
    simp [fill,hd]
  simp [fill,hj]

omit [Fintype D] in
lemma run_cons (P : Marginals D L C) (X : D → L → C) (h : ArraySpace D L C E)
    (z : D → L × C) (d : D) (ds : List D) :
    run P.row X h (d :: ds) z =
      ∑ i, run P.row X h ds (Function.update z d (i,X d i)) := by
  rw [run,Row.sumMap,LinearMap.sum_apply,Finset.sum_apply]
  rfl

lemma run_labels (P : Marginals D L C) (X : D → L → C) (h : ArraySpace D L C E)
    (z : D → L × C) (hd : ds.Nodup) :
    run P.row X h ds z =
      total (fun _ _ => 1) ds (Prod.fst ∘ z) (fun l => h (fill ds X z l)) := by
  induction ds generalizing z with
  | nil =>
    rw [total_nil,run]
    exact congrArg h (by funext j; simp [fill])
  | cons d ds ih =>
    obtain ⟨ho,hn⟩ := List.nodup_cons.mp hd
    rw [run_cons,total_cons _ _ _ ho]
    refine sum_congr rfl fun i _ => ?_
    have he : Prod.fst ∘ Function.update z d (i,X d i) = Function.update (Prod.fst ∘ z) d i := by
      funext j
      by_cases hj : j = d <;> simp [hj]
    rw [ih _ hn,he,one_smul]
    simp only [fill_update X z _ ho]

def statistic (h : ArraySpace D L C E) (X : D → L → C) :=
  ∑ l : D → L, h (fun j => (l j,X j (l j)))

theorem run_full (P : Marginals D L C) (X : D → L → C) (h : ArraySpace D L C E)
    (z : D → L × C) (hd : ds.Nodup) (hs : ∀ j, j ∈ ds) :
    run P.row X h ds z = statistic h X := by
  rw [run_labels P X h z hd,total_full _ _ _ hs]
  simp only [prod_const_one,one_smul,statistic]
  exact sum_congr rfl fun l _ => congrArg h (by funext j; simp [fill,hs])

theorem law_statistic (P : Marginals D L C) (h : ArraySpace D L C E)
    (z : D → L × C) (hd : ds.Nodup) (hs : ∀ j, j ∈ ds) (loss : E → ℝ) :
    BanachMoments.average (ds.map P.row) (fun f : ArraySpace D L C E => loss (f z)) h =
      ∑ X : D → L → C, (∏ j, ∏ i, P.mass j i (X j i)) * loss (statistic h X) := by
  rw [average_full _ (fun j _ => (z j).2) _ _ hd hs]
  refine sum_congr rfl fun X _ => ?_
  rw [run_full P X h z hd hs]
  rfl

end SomeBounds.Decoupling.ExplicitRows
end

-- SlotLaw.lean

/-!
# Distribution of the whole table of codes

The outer product draws the independent rows. Within a row, the
labels can all have different laws and different coding maps.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ExplicitRows

open FiniteCells

variable {D L C S : Type*} [Fintype D] [Fintype L] [Fintype C] [MeasurableSpace S]
  {ν : D → L → Measure S} [∀ j i, IsProbabilityMeasure (ν j i)]
  {u : D → L → S → C}

lemma read_integral (Q : D → Measure S) [∀ j, IsProbabilityMeasure (Q j)]
    {q : D → S → C} (hq : partitioned q) (v : (D → C) → ℝ) :
    (∫ x, read q v x ∂Measure.pi Q) = ∑ z, (∏ j, mass Q q j (z j)) * v z := by
  rw [read_sum,integral_finsetSum univ (μ := Measure.pi Q)
    (f := fun z => (cell q z).indicator (fun _ => v z))
    (fun z _ => (integrable_const _).indicator (cell_meas hq z))]
  exact sum_congr rfl fun z _ => by
    rw [integral_indicator (cell_meas hq z),setIntegral_const,cell_mass,smul_eq_mul]

abbrev rows (ν : D → L → Measure S) := Measure.pi (fun j => Measure.pi (ν j))

def encode (u : D → L → S → C) (x : D → L → S) (j : D) (i : L) := u j i (x j i)

omit [Fintype D] [Fintype C] in
lemma row_cells (hu : ∀ j i c, MeasurableSet (u j i ⁻¹' {c})) :
    partitioned (fun j => code (u j)) := fun j z => cell_meas (hu j) z

lemma encode_integrable (ν : D → L → Measure S) [∀ j i, IsProbabilityMeasure (ν j i)]
    (hu : ∀ j i c, MeasurableSet (u j i ⁻¹' {c})) (v : (D → L → C) → ℝ) :
    Integrable (fun x => v (encode u x)) (rows ν) :=
  read_integrable (fun j => Measure.pi (ν j)) (row_cells hu) v

theorem encode_integral (ν : D → L → Measure S) [∀ j i, IsProbabilityMeasure (ν j i)]
    (hu : ∀ j i c, MeasurableSet (u j i ⁻¹' {c})) (v : (D → L → C) → ℝ) :
    (∫ x, v (encode u x) ∂rows ν) =
      ∑ X, (∏ j, ∏ i, (ν j i).real (u j i ⁻¹' {X j i})) * v X := by
  refine (read_integral (fun j => Measure.pi (ν j)) (row_cells hu) v).trans ?_
  refine sum_congr rfl fun X _ => congrArg (· * v X) ?_
  exact prod_congr rfl fun j _ => cell_mass (ν j) (u j) (X j)

end SomeBounds.Decoupling.ExplicitRows
end

-- SlotIdentity.lean

/-!
# The finite average is the expectation of the sum on the original space

Every tuple reads its entries from one array of independent rows.
A loss can be arbitrary because the coded array takes finitely many
values. This covers moments and threshold indicators.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ExplicitRows
open BanachMoments

open FiniteCells
variable {D L C E S : Type*} [Fintype D] [Fintype L] [Fintype C]
  [MeasurableSpace S] [NormedAddCommGroup E] [NormedSpace ℝ E] {ds : List D}
  {ν : D → L → Measure S} [∀ j i, IsProbabilityMeasure (ν j i)]
  {u : D → L → S → C} {g : (D → L) → (D → S) → E}

def selectLabels (l : D → L) (x : D → L → S) (j : D) := x j (l j)

lemma selection_law (ν : D → L → Measure S) [∀ j i, IsProbabilityMeasure (ν j i)]
    (l : D → L) : MeasurePreserving (selectLabels l) (rows ν) (Measure.pi (laws ν l)) :=
  measurePreserving_pi (fun j => Measure.pi (ν j)) (fun j => ν j (l j))
    (f := fun j => Function.eval (l j)) (fun j => measurePreserving_eval (ν j) (l j))

def observed (ν : D → L → Measure S) (u : D → L → S → C)
    (g : (D → L) → (D → S) → E) (x : D → L → S) :=
  ∑ l : D → L, FiniteCells.average (laws ν l) (maps u l) (g l)
    (code (maps u l) (selectLabels l x))

omit [Fintype C] [∀ j i, IsProbabilityMeasure (ν j i)] in
lemma observed_eq (ν : D → L → Measure S) (u : D → L → S → C)
    (g : (D → L) → (D → S) → E) (x : D → L → S) :
    observed ν u g x = statistic (table ν u g) (encode u x) := rfl

theorem expected_loss (H : Input ν u g) (z : D → L × C)
    (hd : ds.Nodup) (hs : ∀ j, j ∈ ds) (loss : E → ℝ) :
    BanachMoments.average (ds.map (weights H).row) (fun f : ArraySpace D L C E => loss (f z))
      (table ν u g) = ∫ x, loss (observed ν u g x) ∂rows ν := by
  rw [law_statistic _ _ _ hd hs loss]
  exact (encode_integral ν H.cells (fun X => loss (statistic (table ν u g) X))).symm

omit [NormedSpace ℝ E] in
lemma encode_lp (ν : D → L → Measure S) [∀ j i, IsProbabilityMeasure (ν j i)]
    (hu : ∀ j i c, MeasurableSet (u j i ⁻¹' {c})) (V : (D → L → C) → E) (p : ℝ≥0∞) :
    MemLp (fun x => V (encode u x)) p (rows ν) := by
  have ht : Integrable (fun x => V (encode u x)) (rows ν) :=
    read_integrable (fun j => Measure.pi (ν j)) (row_cells hu) V
  refine MemLp.of_bound ht.aestronglyMeasurable (∑ X, ‖V X‖) ?_
  refine ae_of_all _ fun x => ?_
  exact single_le_sum (f := fun X => ‖V X‖) (fun _ _ => norm_nonneg _)
    (mem_univ (encode u x))

lemma observed_lp (H : Input ν u g) (p : ℝ≥0∞) : MemLp (observed ν u g) p (rows ν) := by
  have he : observed ν u g = fun x => statistic (table ν u g) (encode u x) :=
    funext (observed_eq ν u g)
  rw [he]
  exact encode_lp ν H.cells _ p

end SomeBounds.Decoupling.ExplicitRows
end

-- SlotMoment.lean

/-!
# Moment and probability for the coded sum

Use the actual sum of coded kernels on the original product space
on the left. The right side is the finite three-branch expansion.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ExplicitRows
open BanachMoments

open FiniteCells
variable {D C E S : Type*} [Fintype D] [Fintype C] [MeasurableSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {ds : List D} {n : ℕ} {p : ℝ}
  {ν : D → Fin n → Measure S} [∀ j i, IsProbabilityMeasure (ν j i)]
  {u : D → Fin n → S → C} {g : (D → Fin n) → (D → S) → E}

def bound (H : Input ν u g) (ds : List D) (p : ℝ) (z : D → Fin n × C) :=
  ((1024:ℝ)^p)^ds.length * BanachMoments.expand p (ds.map (weights H).row)
    ((normSeminorm ℝ E).comp (LinearMap.proj z)) (table ν u g)

theorem observed_moment (H : Input ν u g) (z : D → Fin n × C)
    (hd : ds.Nodup) (hs : ∀ j, j ∈ ds) (hp : 2 ≤ p) :
    (∫ x, ‖observed ν u g x‖ ^ p ∂rows ν) ≤ bound H ds p z := by
  rw [← expected_loss H z hd hs (fun y => ‖y‖ ^ p)]
  exact cell_moment H ds hd hp z

omit [∀ j i, IsProbabilityMeasure (ν j i)] in
lemma observed_event (H : Input ν u g) (t : ℝ) :
    MeasurableSet {x | t < ‖observed ν u g x‖} := by
  let W := fun X => ‖statistic (table ν u g) X‖
  have he : (fun x => ‖observed ν u g x‖) = read (fun j => code (u j)) W := by
    funext x
    rw [observed_eq]
    rfl
  refine measurableSet_lt measurable_const (show Measurable (fun x => ‖observed ν u g x‖) from ?_)
  rw [he,read_sum]
  exact Finset.measurable_fun_sum _ fun X _ =>
    measurable_const.indicator (cell_meas (row_cells H.cells) X)

theorem observed_tail (H : Input ν u g) (z : D → Fin n × C)
    (hd : ds.Nodup) (hs : ∀ j, j ∈ ds) (hp : 2 ≤ p) :
    (rows ν).real {x | Real.exp 1 * (bound H ds p z) ^ p⁻¹ < ‖observed ν u g x‖} ≤
      Real.exp (-p) := by
  let t := Real.exp 1 * (bound H ds p z) ^ p⁻¹
  let loss := fun y : E => if t < ‖y‖ then (1:ℝ) else 0
  have he : (rows ν).real {x | t < ‖observed ν u g x‖} =
      ∫ x, loss (observed ν u g x) ∂rows ν := by
    rw [← integral_indicator_one (observed_event H t)]
    simp [Set.indicator,loss]
  rw [he,← expected_loss H z hd hs loss]
  exact cell_tail H ds hd hp z

end SomeBounds.Decoupling.ExplicitRows
end

-- SlotLp.lean

/-!
# The finite approximation in the norm used for the limit

The power 1/p is monotone on nonnegative numbers. In particular this
step remains valid when the right side is zero.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ExplicitRows
open BanachMoments

open FiniteCells
variable {D C E S : Type*} [Fintype D] [Fintype C] [MeasurableSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {ds : List D} {n : ℕ} {p : ℝ}
  {ν : D → Fin n → Measure S} [∀ j i, IsProbabilityMeasure (ν j i)]
  {u : D → Fin n → S → C} {g : (D → Fin n) → (D → S) → E}

theorem observed_norm (H : Input ν u g) (z : D → Fin n × C)
    (hd : ds.Nodup) (hs : ∀ j, j ∈ ds) (hp : 2 ≤ p) :
    eLpNorm (observed ν u g) (ENNReal.ofReal p) (rows ν) ≤
      ENNReal.ofReal ((bound H ds p z) ^ p⁻¹) := by
  have hp0 : 0 < p := by linarith
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top (observed_lp H _),ENNReal.toReal_ofReal hp0.le]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
    (integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _))
    (observed_moment H z hd hs hp) (inv_nonneg.mpr hp0.le))

def questions (D : Type*) {n : ℕ} (A : Questions S) (j : D) (_ : Fin n) :=
  ask D A j

omit [∀ j i, IsProbabilityMeasure (ν j i)] in
theorem at_questions (ν : D → Fin n → Measure S) (g : (D → Fin n) → (D → S) → E)
    (A : Questions S) :
    observed ν (questions D A) g = coded (laws ν) g selectLabels A := by
  funext x
  rw [coded,Finset.sum_apply]
  rfl

end SomeBounds.Decoupling.ExplicitRows
end

-- SlotLimit.lean

/-!
# Bound a sum under arbitrary product laws by finite expansions

Any common bound for the roots of the finite expansions bounds
the original sum. Each term of the sum reads the stipulated labels
from one and the same array of independent observations.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ExplicitRows
open BanachMoments

open FiniteCells
variable {D E S : Type*} [Fintype D] [MeasurableSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {ds : List D} {n : ℕ} {p : ℝ}
  {ν : D → Fin n → Measure S} [∀ j i, IsProbabilityMeasure (ν j i)]
  {g : (D → Fin n) → (D → S) → E}

structure Kernels (ν : D → Fin n → Measure S) (g : (D → Fin n) → (D → S) → E) (p : ℝ) : Prop where
  measurable : ∀ l, StronglyMeasurable (g l)
  finite : ∀ l, MemLp (g l) (ENNReal.ofReal p) (Measure.pi (laws ν l))
  zero : ∀ l, centered (laws ν l) (g l)

lemma order_one (hp : 2 ≤ p) : 1 ≤ ENNReal.ofReal p := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem Kernels.input (H : Kernels ν g p) (hp : 2 ≤ p) (A : Questions S) :
    Input ν (questions D A) g where
  cells j _ := ask_cells D A j
  meas := H.measurable
  int l := by
    have hl : ∀ j, IsProbabilityMeasure (laws ν l j) :=
      fun j => inferInstanceAs (IsProbabilityMeasure (ν j (l j)))
    exact (H.finite l).integrable (order_one hp)
  zero := H.zero

variable [CompleteSpace E]

theorem from_tables (H : Kernels ν g p) (hd : ds.Nodup) (hs : ∀ j, j ∈ ds) (hp : 2 ≤ p)
    {B : ℝ≥0∞}
    (hb : ∀ (A : Questions S) (z : D → Fin n × Answers A),
      ENNReal.ofReal ((bound (H.input hp A) ds p z) ^ p⁻¹) ≤ B) :
    eLpNorm (∑ l, g l ∘ selectLabels l) (ENNReal.ofReal p) (rows ν) ≤ B := by
  cases isEmpty_or_nonempty (D → Fin n) with
  | inl h => simp
  | inr h =>
    obtain ⟨l⟩ := h
    have hl : ∀ i j, IsProbabilityMeasure (laws ν i j) :=
      fun i j => inferInstanceAs (IsProbabilityMeasure (ν j (i j)))
    refine pass_bound (selection_law ν) H.finite (order_one hp) ENNReal.ofReal_ne_top ?_
    intro A
    let z : D → Fin n × Answers A := fun j => (l j,fun _ => false)
    rw [← at_questions]
    exact (observed_norm (H.input hp A) z hd hs hp).trans (hb A z)

theorem finite_sup (H : Kernels ν g p) (hd : ds.Nodup) (hs : ∀ j, j ∈ ds) (hp : 2 ≤ p) :
    eLpNorm (∑ l, g l ∘ selectLabels l) (ENNReal.ofReal p) (rows ν) ≤
      ⨆ (A : Questions S) (z : D → Fin n × Answers A),
        ENNReal.ofReal ((bound (H.input hp A) ds p z) ^ p⁻¹) := by
  refine from_tables H hd hs hp fun A z => ?_
  exact le_iSup_of_le A (le_iSup_of_le z le_rfl)

end SomeBounds.Decoupling.ExplicitRows
end

-- SlotMarkov.lean

/-!
# From a norm bound to a moment and a strict tail

The case of a zero upper bound is included. There the p-th power
vanishes almost everywhere and the strict event is null.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ExplicitRows
open BanachMoments

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  {Q : Measure Ω} [IsFiniteMeasure Q] {p b : ℝ} {Z : Ω → E}

omit [IsFiniteMeasure Q] in
lemma power_integral (hp : 0 < p) (hb : 0 ≤ b)
    (hf : MemLp Z (ENNReal.ofReal p) Q)
    (he : eLpNorm Z (ENNReal.ofReal p) Q ≤ ENNReal.ofReal (b ^ p⁻¹)) :
    (∫ x, ‖Z x‖ ^ p ∂Q) ≤ b := by
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf,ENNReal.toReal_ofReal hp.le] at he
  have hn : 0 ≤ ∫ x, ‖Z x‖ ^ p ∂Q :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  exact (Real.rpow_le_rpow_iff hn hb (inv_pos.mpr hp)).mp
    ((ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hb _)).mp he)

lemma power_strict (hp : 0 < p) (hb : 0 ≤ b)
    (hf : MemLp Z (ENNReal.ofReal p) Q) (hm : (∫ x, ‖Z x‖ ^ p ∂Q) ≤ b) :
    Q.real {x | Real.exp 1 * b ^ p⁻¹ < ‖Z x‖} ≤ Real.exp (-p) := by
  have hi : Integrable (fun x => ‖Z x‖ ^ p) Q := by
    simpa only [ENNReal.toReal_ofReal hp.le] using
      hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  have hn (x : Ω) := Real.rpow_nonneg (norm_nonneg (Z x)) p
  rcases hb.eq_or_lt with hb | hb
  · subst b
    rw [Real.zero_rpow (inv_ne_zero hp.ne'),mul_zero]
    have he := (integral_eq_zero_iff_of_nonneg hn hi).mp (hm.antisymm (integral_nonneg hn))
    have hz : Q {x | 0 < ‖Z x‖} = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp he)
      exact fun x hx => (Real.rpow_pos_of_pos (show 0 < ‖Z x‖ from hx) p).ne'
    rw [measureReal_def,hz,ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  let t := Real.exp 1 * b ^ p⁻¹
  have ht : 0 < t := by unfold t; positivity
  have he : t ^ p = Real.exp p * b := by
    rw [show t = Real.exp 1 * b ^ p⁻¹ from rfl,Real.mul_rpow (Real.exp_pos _).le
      (Real.rpow_nonneg hb.le _),Real.exp_one_rpow,Real.rpow_inv_rpow hb.le hp.ne']
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos ht p)
  have hs : {x | t < ‖Z x‖} ⊆ {x | t ^ p ≤ ‖Z x‖ ^ p} :=
    fun _ h => Real.rpow_le_rpow ht.le (le_of_lt h) hp.le
  refine (mul_le_mul_of_nonneg_left (measureReal_mono hs) (Real.rpow_nonneg ht.le p)).trans ?_
  refine ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hn) hi (t ^ p)).trans hm).trans_eq ?_
  rw [he,Real.exp_neg,mul_right_comm,mul_inv_cancel₀ (Real.exp_pos p).ne',one_mul]

end SomeBounds.Decoupling.ExplicitRows
end

-- SlotResult.lean

/-!
# A common finite expansion bound gives both conclusions for the original sum

All kernels are centered almost everywhere under their own product
laws. The same array of observations is used in every summand.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ExplicitRows
open BanachMoments

open FiniteCells
variable {D E S : Type*} [Fintype D] [MeasurableSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {ds : List D} {n : ℕ} {p : ℝ}
  {ν : D → Fin n → Measure S} [∀ j i, IsProbabilityMeasure (ν j i)]
  {g : (D → Fin n) → (D → S) → E}

variable {b : ℝ}

def original (g : (D → Fin n) → (D → S) → E) :=
  ∑ l, g l ∘ selectLabels l

lemma original_lp (H : Kernels ν g p) : MemLp (original g) (ENNReal.ofReal p) (rows ν) :=
  memLp_finsetSum' univ fun l _ => (H.finite l).comp_measurePreserving (selection_law ν l)

variable [CompleteSpace E]

theorem moment_tail (H : Kernels ν g p) (hd : ds.Nodup) (hs : ∀ j, j ∈ ds) (hp : 2 ≤ p)
    (hb : 0 ≤ b)
    (hu : ∀ (A : Questions S) (z : D → Fin n × Answers A), bound (H.input hp A) ds p z ≤ b) :
    (∫ x, ‖original g x‖ ^ p ∂rows ν) ≤ b ∧
    (rows ν).real {x | Real.exp 1 * b ^ p⁻¹ < ‖original g x‖} ≤ Real.exp (-p) := by
  have hp0 : 0 < p := by linarith
  have hm : (∫ x, ‖original g x‖ ^ p ∂rows ν) ≤ b := by
    refine power_integral hp0 hb (original_lp H) (from_tables H hd hs hp ?_)
    intro A z
    have hn := (integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)).trans
      (observed_moment (H.input hp A) z hd hs hp)
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hn (hu A z) (inv_pos.mpr hp0).le)
  exact ⟨hm,power_strict hp0 hb (original_lp H) hm⟩

end SomeBounds.Decoupling.ExplicitRows
end

-- SlotOrder.lean

/-!
# Put the average outside every test supremum

Each branch remembers the rows to average. The test and individual
branches modify the seminorm immediately. At a leaf take the means
of this seminorm and only then raise the result to the p-th power.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ExplicitRows
open BanachMoments

variable {L S V : Type*} [Fintype L] [Fintype S] [AddCommGroup V] [Module ℝ V]
  {r s : Row L S V} {ms : List (Row L S V)} {N K : Seminorm ℝ V}

def ordered (p : ℝ) (v : V) :
    List (Row L S V) → List (Row L S V) → Seminorm ℝ V → ℝ
  | [], ms, M => means ms M v ^ p
  | t :: ts, ms, M =>
    ordered p v ts (t :: ms) M + p^(p/2) * ordered p v ts ms (t.weak M) +
      p^p * ∑ i, ∑ a, t.mass i a * ordered p v ts ms (M.comp (t.put i a))

omit [Fintype L] in
lemma reverse_compatible (h : Compatible r s) : Compatible s r :=
  fun i a j b y => (h j b i a y).symm

variable {p : ℝ} {rs : List (Row L S V)}

lemma collect (v : V) (hp : 0 ≤ p) (hs : rs.Pairwise Compatible)
    (hc : ∀ s ∈ rs, ∀ t ∈ ms, Compatible s t)
    (h : ∀ y, K y ≤ means ms N y) :
    expand p rs K v ≤ ordered p v rs ms N := by
  induction rs generalizing ms N K with
  | nil => exact Real.rpow_le_rpow (apply_nonneg K v) (h v) hp
  | cons t ts ih =>
    obtain ⟨ht,hr⟩ := List.pairwise_cons.mp hs
    have ha := hc t List.mem_cons_self
    have hb : ∀ s ∈ ts, ∀ a ∈ ms, Compatible s a :=
      fun s h' => hc s (List.mem_cons_of_mem t h')
    have hd : ∀ s ∈ ts, ∀ a ∈ t :: ms, Compatible s a := by
      intro s hmem a h'
      rcases List.mem_cons.mp h' with rfl | ha'
      · exact reverse_compatible (ht s hmem)
      exact hb s hmem a ha'
    rw [expand,ordered]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · exact ih (N := N) hr hd (mean_mono t h)
    · exact mul_le_mul_of_nonneg_left (ih (N := t.weak N) hr hb (through_test ha h))
        (Real.rpow_nonneg hp _)
    · refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (t.pos i a)) (Real.rpow_nonneg hp _)
      exact ih (N := N.comp (t.put i a)) hr hb (through_put ha h i a)

theorem expand_ordered (N : Seminorm ℝ V) (v : V) (hp : 0 ≤ p)
    (hs : rs.Pairwise Compatible) : expand p rs N v ≤ ordered p v rs [] N :=
  collect v hp hs (by simp) (fun _ => le_rfl)

end SomeBounds.Decoupling.ExplicitRows
end

-- SlotCombined.lean

/-!
# Uniform bounds with all means outside the test suprema

The sorted expansion is an upper bound for each finite table. A
common bound therefore controls both the moment and the strict
tail of the unrestricted original sum.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ExplicitRows
open BanachMoments

open FiniteCells
variable {D C E S : Type*} [Fintype D] [Fintype C] [MeasurableSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {ds : List D} {n : ℕ} {p : ℝ}
  {ν : D → Fin n → Measure S} [∀ j i, IsProbabilityMeasure (ν j i)]
  {u : D → Fin n → S → C} {g : (D → Fin n) → (D → S) → E}

def outside (H : Input ν u g) (ds : List D) (p : ℝ) (z : D → Fin n × C) :=
  ((1024:ℝ)^p)^ds.length * ordered p (table ν u g) (ds.map (weights H).row) []
    ((normSeminorm ℝ E).comp (LinearMap.proj z))

lemma bound_outside (H : Input ν u g) (hd : ds.Nodup) (hp : 0 ≤ p)
    (z : D → Fin n × C) : bound H ds p z ≤ outside H ds p z := by
  have hs : (ds.map ((weights H).row (E := E))).Pairwise Compatible := by
    rw [List.pairwise_map]
    exact hd.imp fun h => distinct (weights H) h
  exact mul_le_mul_of_nonneg_left (expand_ordered _ _ hp hs) (by positivity)

theorem sorted_moment_tail [CompleteSpace E] (H : Kernels ν g p)
    (hd : ds.Nodup) (hs : ∀ j, j ∈ ds) (hp : 2 ≤ p) {b : ℝ} (hb : 0 ≤ b)
    (hu : ∀ (A : Questions S) (z : D → Fin n × Answers A), outside (H.input hp A) ds p z ≤ b) :
    (∫ x, ‖original g x‖ ^ p ∂rows ν) ≤ b ∧
    (rows ν).real {x | Real.exp 1 * b ^ p⁻¹ < ‖original g x‖} ≤ Real.exp (-p) :=
  moment_tail H hd hs hp hb fun A z =>
    (bound_outside (H.input hp A) hd (by linarith) z).trans (hu A z)

end SomeBounds.Decoupling.ExplicitRows
end

-- SlotFormula.lean

/-!
# Mixed moments written with families of tests

After all slots have been assigned, take the supremum over the
simultaneous tests, average the rows, and raise to p. Each individual
slot contributes a sum over labels and an average of its observation.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ExplicitRows
open BanachMoments

variable {L S V : Type*} [Fintype L] [Fintype S] [AddCommGroup V] [Module ℝ V]
  {r s : Row L S V} {ms : List (Row L S V)} {N K : Seminorm ℝ V}
variable {E : Type*} [NormedAddCommGroup E] {F : Set (V → E)}

def mixed (p : ℝ) (v : V) :
    List (Row L S V) → List (Row L S V) → Set (V → E) → ℝ
  | [], ms, G => integrated ms G v ^ p
  | t :: ts, ms, G =>
    mixed p v ts (t :: ms) G + p^(p/2) * mixed p v ts ms (testing t G) +
      p^p * ∑ i, ∑ a, t.mass i a * mixed p v ts ms (individual t i a G)

theorem mixed_eq (p : ℝ) (v : V) (rs ms : List (Row L S V)) (h : Represents N F) :
    mixed p v rs ms F = ordered p v rs ms N := by
  induction rs generalizing ms N F with
  | nil => rw [mixed,ordered,integrated_eq ms h]
  | cons t ts ih =>
    rw [mixed,ordered,ih _ h,ih _ (test_family t h)]
    simp only [fun i a => ih ms (fixed_family t h i a)]

open FiniteCells
variable {D C S₀ : Type*} [Fintype D] [Fintype C] [MeasurableSpace S₀]
  [NormedSpace ℝ E] {ds : List D} {n : ℕ} {p : ℝ}
  {ν : D → Fin n → Measure S₀} [∀ j i, IsProbabilityMeasure (ν j i)]
  {u : D → Fin n → S₀ → C} {g : (D → Fin n) → (D → S₀) → E}

def formula (H : Input ν u g) (ds : List D) (p : ℝ) (z : D → Fin n × C) :=
  ((1024:ℝ)^p)^ds.length * mixed p (table ν u g) (ds.map (weights H).row) []
    {fun h : ArraySpace D (Fin n) C E => h z}

theorem formula_eq (H : Input ν u g) (ds : List D) (p : ℝ) (z : D → Fin n × C) :
    formula H ds p z = outside H ds p z := by
  have h : Represents ((normSeminorm ℝ E).comp (LinearMap.proj z))
      {fun f : ArraySpace D (Fin n) C E => f z} := by
    refine ⟨Set.singleton_nonempty _,fun f b => ?_⟩
    simp only [Set.mem_singleton_iff,forall_eq]
    rfl
  exact congrArg (fun x : ℝ => ((1024:ℝ)^p)^ds.length * x) (mixed_eq p (table ν u g) (ds.map (weights H).row) [] h)

theorem mixed_moment_tail [CompleteSpace E] (H : Kernels ν g p)
    (hd : ds.Nodup) (hs : ∀ j, j ∈ ds) (hp : 2 ≤ p) {b : ℝ} (hb : 0 ≤ b)
    (hu : ∀ (A : Questions S₀) (z : D → Fin n × Answers A), formula (H.input hp A) ds p z ≤ b) :
    (∫ x, ‖original g x‖ ^ p ∂rows ν) ≤ b ∧
    (rows ν).real {x | Real.exp 1 * b ^ p⁻¹ < ‖original g x‖} ≤ Real.exp (-p) :=
  sorted_moment_tail H hd hs hp hb fun A z =>
    (formula_eq (H.input hp A) ds p z).symm.trans_le (hu A z)

end SomeBounds.Decoupling.ExplicitRows
end

-- CellLift.lean

/-!
# Lift a test from the finite cells

The lifted test takes the same value throughout a cell. Its squared
norm and its integral against the original kernel are the finite
weighted sums. A cell of mass zero contributes zero to both.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.FiniteCells

variable {D S C E : Type*} [Fintype D] [Fintype C] [MeasurableSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {P : D → Measure S} [∀ j, IsProbabilityMeasure (P j)]
  {q : D → S → C} {h : (D → S) → E}

omit [CompleteSpace E] [∀ j, IsProbabilityMeasure (P j)] in
lemma integral_by_cells (hq : partitioned q) {f : (D → S) → E}
    (hi : ∀ z, IntegrableOn f (cell q z) (Measure.pi P)) :
    (∫ x, f x ∂Measure.pi P) = ∑ z, ∫ x in cell q z, f x ∂Measure.pi P := by
  have hd : Pairwise (fun y z => Disjoint (cell q y) (cell q z)) := by
    intro y z hy
    exact Set.disjoint_left.mpr fun x hx hz => hy ((show code q x = y from hx).symm.trans hz)
  have he : (⋃ z, cell q z) = Set.univ := by ext x; simp [cell]
  rw [← integral_iUnion_fintype (cell_meas hq) hd hi,he,setIntegral_univ]

lemma lift_square (P : D → Measure S) [∀ j, IsProbabilityMeasure (P j)]
    (hq : partitioned q) (v : (D → C) → ℝ) :
    (∫ x, (v (code q x))^2 ∂Measure.pi P) =
      ∑ z, (∏ j, mass P q j (z j)) * (v z)^2 := by
  let F := fun x => (v (code q x))^2
  have he (z) : Set.EqOn (fun _ => (v z)^2) F (cell q z) := by
    intro x hx
    change code q x = z at hx
    simp [F,hx]
  have hi (z) : IntegrableOn F (cell q z) (Measure.pi P) :=
    (integrable_const _).integrableOn.congr_fun (he z) (cell_meas hq z)
  rw [integral_by_cells hq hi]
  refine sum_congr rfl fun z _ => ?_
  rw [← setIntegral_congr_fun (cell_meas hq z) (he z),setIntegral_const,cell_mass,smul_eq_mul]

omit [CompleteSpace E] in
lemma lift_test (hq : partitioned q) (hi : Integrable h (Measure.pi P)) (v : (D → C) → ℝ) :
    (∫ x, v (code q x) • h x ∂Measure.pi P) =
      ∑ z, ((∏ j, mass P q j (z j)) * v z) • average P q h z := by
  let F := fun x => v (code q x) • h x
  have he (z) : Set.EqOn (fun x => v z • h x) F (cell q z) := by
    intro x hx
    change code q x = z at hx
    simp [F,hx]
  have ha (z) : IntegrableOn F (cell q z) (Measure.pi P) :=
    (hi.smul (v z)).integrableOn.congr_fun (he z) (cell_meas hq z)
  rw [integral_by_cells hq ha]
  refine sum_congr rfl fun z _ => ?_
  rw [← setIntegral_congr_fun (cell_meas hq z) (he z),integral_smul,
    mul_comm, mul_smul,← cell_mass,weighted]

end SomeBounds.Decoupling.FiniteCells
end

-- CellMixed.lean

/-!
# Pair with finite tests after fixing the other cells

Keep all the remaining rows on one probability space. A cell B fixes
their codes. Integrating a lifted test over B gives its pairing with
the table obtained by averaging jointly over B and the tested cells.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.FiniteCells

variable {D S C E : Type*} [Fintype D] [Fintype C] [MeasurableSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {P : D → Measure S} [∀ j, IsProbabilityMeasure (P j)]
  {q : D → S → C} {h : (D → S) → E}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {g : Ω × (D → S) → E}

omit [CompleteSpace E] in
lemma on_sections (hq : partitioned q) (hi : Integrable h (Measure.pi P))
    (a : (D → C) → ℝ) :
    (∫ x, a (code q x) • h x ∂Measure.pi P) =
      ∑ z, a z • ∫ x in cell q z, h x ∂Measure.pi P := by
  rw [lift_test hq hi]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_comm,mul_smul,← cell_mass,weighted]

omit [CompleteSpace E] [Fintype C] in
lemma section_int (hi : Integrable g (μ.prod (Measure.pi P))) (A : Set (D → S)) :
    Integrable (fun y => ∫ x in A, g (y,x) ∂Measure.pi P) μ := by
  have ht : Integrable g (μ.prod ((Measure.pi P).restrict A)) := by
    simpa only [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ] using
      (hi.integrableOn (s := Set.univ ×ˢ A))
  exact ht.integral_prod_left

def score (P : D → Measure S) (q : D → S → C) (g : Ω × (D → S) → E)
    (a : (D → C) → ℝ) (y : Ω) := ∫ x, a (code q x) • g (y,x) ∂Measure.pi P

omit [CompleteSpace E] in
lemma score_int (hq : partitioned q) (hi : Integrable g (μ.prod (Measure.pi P)))
    (a : (D → C) → ℝ) : Integrable (score P q g a) μ := by
  have ht := integrable_finsetSum univ fun z _ => (section_int hi (cell q z)).smul (a z)
  refine ht.congr ?_
  filter_upwards [hi.prod_right_ae] with y hy
  exact (on_sections hq hy a).symm

def joint (μ : Measure Ω) (B : Set Ω) (P : D → Measure S) (q : D → S → C)
    (g : Ω × (D → S) → E) (z : D → C) :=
  ((μ.prod (Measure.pi P)).real (B ×ˢ cell q z))⁻¹ •
    ∫ p in B ×ˢ cell q z, g p ∂μ.prod (Measure.pi P)

omit [CompleteSpace E] [Fintype C] in
lemma joint_weight (B : Set Ω) (hi : Integrable g (μ.prod (Measure.pi P)))
    (q : D → S → C) (z : D → C) :
    (∏ j, mass P q j (z j)) • joint μ B P q g z =
      (μ.real B)⁻¹ • ∫ y in B, ∫ x in cell q z, g (y,x) ∂Measure.pi P ∂μ := by
  rw [joint,measureReal_prod_prod,← cell_mass,mul_inv,smul_smul,
    mul_left_comm,← setIntegral_prod g hi.integrableOn]
  by_cases hz : (Measure.pi P).real (cell q z) = 0
  · have he : (μ.prod (Measure.pi P)) (B ×ˢ cell q z) = 0 := by
      rw [Measure.prod_prod,(measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz,mul_zero]
    rw [Measure.restrict_eq_zero.mpr he,integral_zero_measure,smul_zero,smul_zero]
  rw [mul_inv_cancel₀ hz,mul_one]

omit [CompleteSpace E] in
theorem joint_pair (B : Set Ω) (hq : partitioned q) (hi : Integrable g (μ.prod (Measure.pi P)))
    (a : (D → C) → ℝ) :
    (∑ z, ((∏ j, mass P q j (z j)) * a z) • joint μ B P q g z) =
      (μ.real B)⁻¹ • ∫ y in B, score P q g a y ∂μ := by
  have he : score P q g a =ᵐ[μ.restrict B]
      fun y => ∑ z, a z • ∫ x in cell q z, g (y,x) ∂Measure.pi P := by
    filter_upwards [ae_restrict_of_ae hi.prod_right_ae] with y hy
    exact on_sections hq hy a
  rw [integral_congr_ae he,integral_finsetSum univ
    (f := fun z y => a z • ∫ x in cell q z, g (y,x) ∂Measure.pi P) (μ := μ.restrict B)
    (fun z _ =>
    ((section_int hi (cell q z)).smul (a z)).integrableOn),Finset.smul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_comm,mul_smul,joint_weight B hi,integral_smul,smul_comm]


end SomeBounds.Decoupling.FiniteCells
end

-- CellEnvelope.lean

/-!
# A single bound for all tests on a cell

The same measurable envelope bounds every lifted test. The exceptional
null set may depend on the test because we integrate before taking
the supremum over all tests on the finite table.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.FiniteCells

variable {D S C E : Type*} [Fintype D] [Fintype C] [MeasurableSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {P : D → Measure S} [∀ j, IsProbabilityMeasure (P j)]
  {q : D → S → C} {h : (D → S) → E}

variable {Ω I T : Type*} [MeasurableSpace Ω] [Fintype I]
  {μ : Measure Ω} [IsFiniteMeasure μ]
  {ν : I → D → Measure S} [∀ i j, IsProbabilityMeasure (ν i j)]
  {u : I → D → S → C} {g : I → Ω × (D → S) → E}
  {a : T → I → (D → C) → ℝ} {F : Ω → ℝ}

def pairing (μ : Measure Ω) (B : Set Ω) (ν : I → D → Measure S)
    (u : I → D → S → C) (g : I → Ω × (D → S) → E) (v : I → (D → C) → ℝ) :=
  ∑ i, ∑ z, ((∏ j, mass (ν i) (u i) j (z j)) * v i z) • joint μ B (ν i) (u i) (g i) z

omit [CompleteSpace E] in
theorem pairing_eq (B : Set Ω) (hu : ∀ i, partitioned (u i))
    (hi : ∀ i, Integrable (g i) (μ.prod (Measure.pi (ν i)))) (v : I → (D → C) → ℝ) :
    pairing μ B ν u g v = (μ.real B)⁻¹ • ∫ y in B,
      ∑ i, score (ν i) (u i) (g i) (v i) y ∂μ := by
  rw [integral_finsetSum univ (f := fun i => score (ν i) (u i) (g i) (v i))
    (μ := μ.restrict B) (fun i _ => (score_int (hu i) (hi i) (v i)).integrableOn),
    Finset.smul_sum]
  exact sum_congr rfl fun i _ => joint_pair B (hu i) (hi i) (v i)

def Dominates (μ : Measure Ω) (ν : I → D → Measure S) (u : I → D → S → C)
    (g : I → Ω × (D → S) → E) (a : T → I → (D → C) → ℝ) (F : Ω → ℝ) :=
  ∀ t, ∀ᵐ y ∂μ, ‖∑ i, score (ν i) (u i) (g i) (a t i) y‖ ≤ F y

omit [CompleteSpace E] in
lemma pairing_le (B : Set Ω) (hu : ∀ i, partitioned (u i))
    (hi : ∀ i, Integrable (g i) (μ.prod (Measure.pi (ν i))))
    (hf : Integrable F μ) (hb : Dominates μ ν u g a F) (t : T) :
    ‖pairing μ B ν u g (a t)‖ ≤ (μ.real B)⁻¹ * ∫ y in B, F y ∂μ := by
  rw [pairing_eq B hu hi,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
  refine mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _ |>.trans ?_)
    (inv_nonneg.mpr measureReal_nonneg)
  exact integral_mono_ae
    (integrable_finsetSum univ fun i _ => (score_int (hu i) (hi i) (a t i)).integrableOn).norm
    hf.integrableOn (ae_restrict_of_ae (hb t))

def best (μ : Measure Ω) (B : Set Ω) (ν : I → D → Measure S)
    (u : I → D → S → C) (g : I → Ω × (D → S) → E) (a : T → I → (D → C) → ℝ) :=
  ⨆ t, ‖pairing μ B ν u g (a t)‖

omit [CompleteSpace E] in
theorem envelope [Nonempty T] (B : Set Ω) (hu : ∀ i, partitioned (u i))
    (hi : ∀ i, Integrable (g i) (μ.prod (Measure.pi (ν i))))
    (hf : Integrable F μ) (hb : Dominates μ ν u g a F) :
    0 ≤ best μ B ν u g a ∧ best μ B ν u g a ≤ (μ.real B)⁻¹ * ∫ y in B, F y ∂μ := by
  have hs := pairing_le B hu hi hf hb
  obtain ⟨t⟩ := ‹Nonempty T›
  have hd : BddAbove (Set.range fun s => ‖pairing μ B ν u g (a s)‖) := by
    refine ⟨(μ.real B)⁻¹ * ∫ y in B, F y ∂μ, ?_⟩
    rintro _ ⟨s,rfl⟩
    exact hs s
  unfold best
  exact ⟨(norm_nonneg _).trans (le_ciSup hd t),ciSup_le hs⟩


end SomeBounds.Decoupling.FiniteCells
end
