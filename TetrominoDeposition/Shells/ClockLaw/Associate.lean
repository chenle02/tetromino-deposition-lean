/-
Le Chen. Positive association in a finite region, with the exterior fixed. Book, Chapter
16 and L:tt-association. Second clause of `Diameter.ClockLaw`.
-/
module

public import TetrominoDeposition.Shells.ClockLaw.Insert
public import TetrominoDeposition.Cell.AssociationClosure

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Shells.Fresh

open Cell (AxisZ RecordZ Tag Horizon ClockField)
open Graphical (Counts regular ring)
open Diameter (Region)

universe u

/-- Replace the launches of x up to the horizon b by those of y. -/
def fresh (b : Horizon) (x y : RecordZ) : RecordZ := mix 0 b x y

lemma fresh_meas (b : Horizon) : Measurable fun z : RecordZ × RecordZ => fresh b z.1 z.2 :=
  measurable_fst.comp ((Cell.halfSwap_meas 0).comp (Cell.halfSwap_meas b))

lemma fresh_simple {b : Horizon} {x y : RecordZ} (hx : Simple x) (hy : Simple y)
    (hd : ∀ p q t, Jump x p t → ¬ Jump y q t) : Simple (fresh b x y) :=
  hx.mix (fun _ => zero_le) hy hd

lemma fresh_jump {b : Horizon} {x y : RecordZ} (hx : Simple x) (hy : Simple y) (p : Tag)
    (t : ℝ≥0) : Jump (fresh b x y) p t ↔
      if t ≤ b p then Jump y p t else Jump x p t := by
  have h0 : ∀ q, (0 : Horizon) q ≤ b q := fun _ => zero_le
  rw [fresh, mix_jump h0 hx hy]
  by_cases ht : 0 < t
  · simp [ht]
  · simp [Jump, ht]

/-- A launch beyond the horizon is not read. -/
lemma fresh_add {b : Horizon} {p : Tag} {u : ℝ≥0} (hu : b p < u) (x y : RecordZ) :
    fresh b x (add p u y) = fresh b x y := by
  have h0 : ∀ q, (0 : Horizon) q ≤ b q := fun _ => zero_le
  funext q t
  rw [fresh, fresh, mix_apply h0, mix_apply h0]
  have e (c : ℝ≥0) (hc : c ≤ b q) : add p u y q (min t c) = y q (min t c) := by
    have : ¬ (p = q ∧ u ≤ min t c) := by
      rintro ⟨rfl, h⟩
      exact absurd (h.trans ((min_le_right _ _).trans hc)) (not_le.mpr hu)
    simp only [add, this, ite_false, add_zero]
  rw [e _ le_rfl, e _ (h0 q)]

variable {α : unitInterval} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Cell.Bits}

lemma stored_simple (h : MarkedClocks α P N B) : ∀ᵐ ω ∂P, Simple (Cell.stored N B ω) := by
  filter_upwards [Graphical.regular_ae h.1] with ω hω
  exact simple_of_half ⟨_, _, hω, rfl⟩

/-- A fixed copy has no launch time in common with a fresh one. -/
lemma no_common (h : MarkedClocks α P N B) {x : RecordZ} (hx : Simple x) :
    ∀ᵐ ω ∂P, ∀ p q t, Jump x p t → ¬ Jump (Cell.stored N B ω) q t := by
  have := (ae_ball_iff hx.countable).mpr fun t _ => no_jump h t
  filter_upwards [this] with ω hω p q t hp
  exact hω t ⟨p, hp⟩ q

/-- The section of a moved event at a fixed exterior. -/
def section' (b : Horizon) (S : AxisZ → AxisZ) (E : Set AxisZ) (x w : RecordZ) :
    Set ClockField := {y | S (fresh b x (Cell.storeField y), w) ∈ E}

lemma section_meas {b : Horizon} {S : AxisZ → AxisZ} (mS : Measurable S) {E : Set AxisZ}
    (mE : MeasurableSet E) (x w : RecordZ) : MeasurableSet (section' b S E x w) := by
  have h1 : Measurable fun y : ClockField => fresh b x (Cell.storeField y) :=
    (fresh_meas b).comp (measurable_const.prodMk Cell.store_meas)
  exact (mS.comp (h1.prodMk measurable_const)) mE

variable {D : Region} {S : AxisZ → AxisZ} {E : Set AxisZ} {x w : RecordZ}

/-- The horizon of a region moved to time zero. -/
def reach (D : Region) : Horizon := face D (D.hi - D.lo)

lemma section_up (h : MarkedClocks α P N B) (hS : Moves D.lo S) (hE : D.Increasing E)
    (hx : Simple x) (hw : Simple w) :
    Cell.MonotoneByInsertion P α (Cell.clocksOf N B) true (section' (reach D) S E x w) := by
  intro p _
  have hc : ({D.hi - D.lo, -D.lo} ∪ ((↑) : ℝ≥0 → ℝ) '' {t | ∃ q, Jump x q t}).Countable :=
    ((countable_singleton _).insert _).union (hx.countable.image _)
  have hv : ∀ᵐ v ∂(volume.restrict (Ioi (0:ℝ))),
      v ∉ ({D.hi - D.lo, -D.lo} ∪ ((↑) : ℝ≥0 → ℝ) '' {t | ∃ q, Jump x q t}) :=
    ae_restrict_of_ae (hc.ae_notMem volume)
  filter_upwards [hv, ae_restrict_mem measurableSet_Ioi] with v hv hv0
  have hv0 : 0 < v := hv0
  lift v to ℝ≥0 using hv0.le
  have hu : 0 < v := hv0
  rw [Real.toNNReal_coe]
  simp only [mem_union, mem_insert_iff, mem_singleton_iff, not_or] at hv
  obtain ⟨⟨hT, h0⟩, hxv⟩ := hv
  have hxv : ∀ q, ¬ Jump x q v := fun q hq => hxv ⟨v, ⟨q, hq⟩, rfl⟩
  filter_upwards [stored_simple h, no_common h hx, no_jump h v] with ω hy hd hn
  change S (fresh (reach D) x (Cell.stored N B ω), w) ∈ E →
    S (fresh (reach D) x (Cell.storeField (Cell.insertAt p v (Cell.clocksOf N B ω))), w) ∈ E
  rw [store_insert]
  change _ → S (fresh (reach D) x (add p v (Cell.stored N B ω)), w) ∈ E
  rcases lt_or_ge (reach D p) v with hb | hb
  · rw [fresh_add hb]
    exact id
  have hp : p.1 ∈ D.sites := by
    by_contra hp
    simp only [reach, face, hp, ite_false] at hb
    exact absurd hb (not_le.mpr hu)
  have hb' : (v : ℝ) ≤ D.hi - D.lo := by
    simp only [reach, face, hp, ite_true] at hb
    exact (Real.le_toNNReal_iff_coe_le' hu).mp hb
  have ha := add_simple (p := p) hy hu hn
  have hd' : ∀ q r t, Jump x q t → ¬ Jump (add p v (Cell.stored N B ω)) r t := by
    intro q r t hq hr
    rcases (add_jump hy hu r t).mp hr with hr | hr
    · exact hd q r t hq hr
    · exact hxv q (hr.1 ▸ hq)
  have hX : RegularAxis (fresh (reach D) x (Cell.stored N B ω), w) :=
    regular_iff.mpr ⟨(fresh_simple hx hy hd).half, hw.half⟩
  have hY : RegularAxis (fresh (reach D) x (add p v (Cell.stored N B ω)), w) :=
    regular_iff.mpr ⟨(fresh_simple hx ha hd').half, hw.half⟩
  refine moved_up hS hE hX hY rfl hu (lt_of_le_of_ne hb' hT) h0 hp (fun q hq => ?_) fun q t => ?_
  · rw [fresh_jump hx hy] at hq
    split_ifs at hq
    · exact hn q hq
    · exact hxv q hq
  · change Jump (fresh _ _ _) q t ↔ Jump (fresh _ _ _) q t ∨ _
    rw [fresh_jump hx ha, fresh_jump hx hy, add_jump hy hu]
    split_ifs with ht
    · rfl
    · refine (or_iff_left ?_).symm
      rintro ⟨rfl, rfl⟩
      exact ht hb

/-- A local event does not see the exterior. -/
lemma section_local (h : MarkedClocks α P N B) (hS : Moves D.lo S) (hE : D.Local fun X => X ∈ E)
    (hx : Simple x) (hw : Simple w) {w' : RecordZ} (hw' : Simple w') :
    P {ω | Cell.clocksOf N B ω ∈ section' (reach D) S E x w} =
      P {ω | S (Cell.stored N B ω, w') ∈ E} := by
  refine measure_congr ?_
  filter_upwards [stored_simple h, no_common h hx] with ω hy hd
  have hX : RegularAxis (fresh (reach D) x (Cell.stored N B ω), w) :=
    regular_iff.mpr ⟨(fresh_simple hx hy hd).half, hw.half⟩
  have hY : RegularAxis (Cell.stored N B ω, w') := regular_iff.mpr ⟨hy.half, hw'.half⟩
  refine moved_local hS hE hX hY fun z hz t ht => ?_
  change Jump (fresh (reach D) x (Cell.stored N B ω)) z t ↔ _
  rw [fresh_jump hx hy, ite_eq_left (by simpa [reach, face, hz] using ht)]

theorem associate (h : MarkedClocks α P N B) (mS : Measurable S)
    (pS : MeasurePreserving S ((P.prod P).map (Prod.map (Cell.stored N B) (Cell.stored N B)))
      ((P.prod P).map (Prod.map (Cell.stored N B) (Cell.stored N B))))
    (hS : Moves D.lo S) {F : Set AxisZ} (mE : MeasurableSet E) (mF : MeasurableSet F)
    (lE : D.Local fun X => X ∈ E) (iE : D.Increasing E) (iF : D.Increasing F) :
    let μ := (P.prod P).map (Prod.map (Cell.stored N B) (Cell.stored N B))
    μ.real E * μ.real F ≤ μ.real (E ∩ F) := by
  intro μ
  have ms := Cell.stored_meas h
  let Q := P.map (Cell.stored N B)
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff ms.aemeasurable).mpr inferInstance
  have hq : MeasurePreserving (Cell.stored N B) P Q := ⟨ms, rfl⟩
  have hμ : μ = Q.prod Q := (Measure.map_prod_map P P ms ms).symm
  have : IsProbabilityMeasure μ := hμ ▸ inferInstance
  let b := reach D
  -- the axis with fresh launches in the window has the law of the axis
  let G : (Ω × Ω) × Ω → AxisZ :=
    fun z => (fresh b (Cell.stored N B z.1.2) (Cell.stored N B z.2), Cell.stored N B z.1.1)
  have hfresh : MeasurePreserving (fun z : RecordZ × RecordZ => fresh b z.1 z.2) (Q.prod Q) Q :=
    measurePreserving_fst.comp ((Cell.halfSwap_law h 0).comp (Cell.halfSwap_law h b))
  have hG : MeasurePreserving G ((P.prod P).prod P) μ := by
    rw [hμ]
    exact Measure.measurePreserving_swap.comp
      ((hq.prod (hfresh.comp (hq.prod hq))).comp (measurePreserving_prodAssoc P P P))
  have hSG : MeasurePreserving (S ∘ G) ((P.prod P).prod P) μ := pS.comp hG
  have sec (A : Set AxisZ) (mA : MeasurableSet A) : μ A = ∫⁻ z, P {ω | Cell.clocksOf N B ω ∈
      section' b S A (Cell.stored N B z.2) (Cell.stored N B z.1)} ∂(P.prod P) := by
    rw [← hSG.measure_preimage mA.nullMeasurableSet, Measure.prod_apply (hSG.measurable mA)]
    rfl
  have q1 := Measure.quasiMeasurePreserving_fst (μ := P) (ν := P)
  have q2 := Measure.quasiMeasurePreserving_snd (μ := P) (ν := P)
  have hs := stored_simple h
  -- the event E does not see the exterior
  have hE : ∀ᵐ z ∂P.prod P, P {ω | Cell.clocksOf N B ω ∈
      section' b S E (Cell.stored N B z.2) (Cell.stored N B z.1)} = μ E := by
    have h1 : MeasurePreserving (S ∘ Prod.map (Cell.stored N B) (Cell.stored N B))
        (P.prod P) μ := pS.comp ⟨ms.prodMap ms, rfl⟩
    filter_upwards [q1.ae hs, q2.ae hs] with z hw hx
    rw [← h1.measure_preimage mE.nullMeasurableSet, Measure.prod_apply_symm (h1.measurable mE)]
    have h2 : ∀ᵐ v ∂P, P ((fun ω => (ω, v)) ⁻¹'
        ((S ∘ Prod.map (Cell.stored N B) (Cell.stored N B)) ⁻¹' E)) = P {ω |
          Cell.clocksOf N B ω ∈ section' b S E (Cell.stored N B z.2) (Cell.stored N B z.1)} := by
      filter_upwards [hs] with v hv
      exact (section_local h hS lE hx hw hv).symm
    rw [lintegral_congr_ae h2, lintegral_const, measure_univ, mul_one]
  have main : μ E * μ F ≤ μ (E ∩ F) := by
    rw [sec F mF, sec (E ∩ F) (mE.inter mF), ← lintegral_const_mul' _ _ (measure_ne_top μ E)]
    refine lintegral_mono_ae ?_
    filter_upwards [hE, q1.ae hs, q2.ae hs] with z hz hw hx
    rw [← hz]
    have hA := (Cell.association α Ω P N B h).2 Bool true
      (fun i => section' b S (if i then E else F) (Cell.stored N B z.2) (Cell.stored N B z.1))
      (fun i => section_meas mS (by cases i <;> assumption) _ _)
      (fun i => section_up h hS (by cases i <;> assumption) hx hw)
    simp only [Fintype.prod_bool, Bool.forall_bool, ite_true, Bool.false_eq_true, ite_false] at hA
    rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (measure_ne_top _ _), ENNReal.toReal_mul]
    refine hA.trans (measureReal_mono fun ω hω => ⟨hω.2, hω.1⟩)
  have := ENNReal.toReal_mono (measure_ne_top _ _) main
  rwa [ENNReal.toReal_mul] at this

end TetrominoDeposition.Shells.Fresh
