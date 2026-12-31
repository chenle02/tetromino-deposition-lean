/-
Le Chen. Second statement. The laws of the exchanges and the fillings. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OperationsMeas
public import TetrominoDeposition.Shells.AxisShift.Closure
public import TetrominoDeposition.Cell.SwapClosure

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Classical

namespace TetrominoDeposition.Exchange.Ops

open Shells Shells.Fresh
open Cell (AxisZ RecordZ Copies Horizon Tag exchangeAt fillAt)
open Graphical (Counts test_forall)

universe u

/-! ### The clocks on the chosen space -/

/-- What is used of the law of one clock and the translation. -/
structure ClockLaws (C : ℝ → ℤ → AxisZ → AxisZ) (μ : Measure Clock) (R : Measure AxisZ) : Prop where
  val : MeasurePreserving (Subtype.val : Clock → AxisZ) μ R
  quiet : ∀ t : ℝ, ∀ᵐ X ∂μ, ∀ k, ¬ Launch X.1 t k
  move : ∀ a d, MeasurePreserving (C a d) R R
  exchange : ∀ b, MeasurePreserving (exchangeAt b) (R.prod R) (R.prod R)
  refill : ∀ b, MeasurePreserving (uncurry (fillAt b)) ((R.prod R).prod (R.prod R)) (R.prod R)

lemma quiet_meas (t : ℝ) : MeasurableSet {X : Clock | ∀ k, ¬ Launch X.1 t k} := by
  have : MeasurableSet {X : Clock | ∀ k, ¬ Fires X.1 t k} :=
    test_forall fun k => (fires_meas measurable_subtypeVal measurable_const k).compl
  convert this using 1
  ext X
  exact forall_congr' fun k => not_congr (fires_iff X.2 t k).symm

/-- A law on the chosen space with the given image. -/
lemma chosen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → AxisZ} (hf : Measurable f) (hr : ∀ᵐ ω ∂P, RegularAxis (f ω))
    (hq : ∀ t : ℝ, ∀ᵐ ω ∂P, ∀ k, ¬ Launch (f ω) t k) :
    ∃ μ : Measure Clock, IsProbabilityMeasure μ ∧ μ.map Subtype.val = P.map f ∧
      ∀ t : ℝ, ∀ᵐ X ∂μ, ∀ k, ¬ Launch X.1 t k := by
  obtain ⟨E,hE,hm,h0⟩ := exists_measurable_superset_of_null (ae_iff.mp hr)
  have hg {ω : Ω} (h : ω ∉ E) : RegularAxis (f ω) := by
    by_contra hn
    exact h (hE hn)
  let F : Ω → Clock := fun ω => if h : ω ∈ E then ⟨0,empty_axis⟩ else ⟨f ω,hg h⟩
  have hv : Subtype.val ∘ F = fun ω => if ω ∈ E then 0 else f ω := by
    funext ω
    simp only [comp_apply,F]
    split_ifs <;> rfl
  have hF : Measurable F := measurable_comap_iff.mpr (hv ▸ Measurable.ite hm measurable_const hf)
  have he : Subtype.val ∘ F =ᵐ[P] f := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with ω h
    rw [hv]
    exact ite_eq_right h
  refine ⟨P.map F,(Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance,?_,fun t => ?_⟩
  · rw [Measure.map_map measurable_subtypeVal hF]
    exact Measure.map_congr he
  · rw [ae_map_iff hF.aemeasurable (quiet_meas t)]
    filter_upwards [he,hq t] with ω h1 h2 k
    have : (F ω).1 = f ω := h1
    rw [this]
    exact h2 k

lemma launches_countable {X : AxisZ} (hX : RegularAxis X) : {t | ∃ k, Launch X t k}.Countable := by
  obtain ⟨h1,h2⟩ := axis_simple.mp hX
  have key {x : RecordZ} (hx : Simple x) : {t | ∃ p, Jump x p t}.Countable := by
    refine (countable_iUnion fun p => countable_iUnion fun n : ℕ =>
      (hx.finite p n).countable).mono ?_
    rintro t ⟨p,hp⟩
    obtain ⟨n,hn⟩ := exists_nat_ge t
    exact mem_iUnion₂.mpr ⟨p,n,hn,hp⟩
  refine (((key h1).image fun t : ℝ≥0 => (t:ℝ)).union
    ((key h2).image fun t : ℝ≥0 => -(t:ℝ))).mono ?_
  rintro t ⟨k,hk⟩
  rw [launch_jump hX] at hk
  split_ifs at hk with h
  · exact .inl ⟨_,⟨k,hk⟩,Real.coe_toNNReal _ h.le⟩
  · refine .inr ⟨_,⟨k,hk⟩,?_⟩
    change -((-t).toNNReal:ℝ) = t
    rw [Real.coe_toNNReal _ (neg_nonneg.mpr (not_lt.mp h)),neg_neg]

variable {C : ℝ → ℤ → AxisZ → AxisZ} (hC : Translates C)
  (hm : Measurable fun w : ℝ × ℤ × AxisZ => C w.1 w.2.1 w.2.2) (A : ℝ)
  {μ : Measure Clock} [IsProbabilityMeasure μ] {R : Measure AxisZ}
  (hl : ClockLaws C μ R) {b : Horizon} (o : Cut × Cut)

/-! ### Fixed cuts -/

include hC hm hl in
/-- At fixed cuts almost every pair of clocks is good. -/
lemma good_ae : ∀ᵐ q ∂μ.prod μ, (o,q) ∈ Good C A := by
  have hs : MeasurableSet {q : Clock × Clock | (o,q) ∈ Good C A} :=
    (good_meas hC hm A).preimage measurable_prodMk_left
  rw [Measure.ae_prod_iff_ae_ae hs]
  filter_upwards [hl.quiet (o.1.1-A),hl.quiet (-(o.2.1-A)+(o.1.1-A))] with X x1 x2
  have hc := (ae_ball_iff (launches_countable (hC (o.1.1-A) o.1.2 X.1 X.2).1)).mpr
    fun t _ => hl.quiet (t+(o.2.1-A))
  filter_upwards [hl.quiet (o.2.1-A),hl.quiet (-(o.1.1-A)+(o.2.1-A)),hc] with Y y1 y2 y3
  have lx := (hC (o.1.1-A) o.1.2 X.1 X.2).2
  have ly := (hC (o.2.1-A) o.2.2 Y.1 Y.2).2
  refine ⟨fun k => ⟨x1 k,y1 k⟩,fun k => ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩,
    fun t k k' h h' => ?_⟩
  · have := ((lx _ k.1 k.2).mp h).2
    rw [neg_add_cancel] at this
    exact launch_zero X.2 _ this
  · exact x2 _ ((lx _ k.1 k.2).mp h).2
  · exact y2 _ ((ly _ k.1 k.2).mp h).2
  · have := ((ly _ k.1 k.2).mp h).2
    rw [neg_add_cancel] at this
    exact launch_zero Y.2 _ this
  · exact y3 t ⟨k,h⟩ _ ((ly t k'.1 k'.2).mp h').2

include hl in
lemma values_law : MeasurePreserving values (μ.prod μ) (R.prod R) := hl.val.prod hl.val

include hl in
lemma view_law : MeasurePreserving (fun q => view C A (o,q)) (μ.prod μ) (R.prod R) :=
  ((hl.move (o.1.1-A) o.1.2).comp hl.val).prod ((hl.move (o.2.1-A) o.2.2).comp hl.val)

variable [IsProbabilityMeasure R]

/-- The translation back to the clocks. -/
def back (C : ℝ → ℤ → AxisZ → AxisZ) (A : ℝ) (o : Cut × Cut) (W : Copies) : Copies :=
  (C (-(o.1.1-A)) (-o.1.2) W.1,C (-(o.2.1-A)) (-o.2.2) W.2)

omit [IsProbabilityMeasure μ] in
include hl in
lemma back_law : MeasurePreserving (back C A o) (R.prod R) (R.prod R) :=
  (hl.move _ _).prod (hl.move _ _)

include hC in
lemma values_back {z : Pairs} (hz : z ∈ Good C A) : values z.2 = back C A z.1 (view C A z) :=
  Prod.ext (view_lift hC _ _ z.2.1.2 fun k => (hz.1 k).1).symm
    (view_lift hC _ _ z.2.2.2 fun k => (hz.1 k).2).symm

/-- Laws on the chosen space are determined by the clocks. -/
lemma law_ext {ν ν' : Measure (Clock × Clock)} (h : ν.map values = ν'.map values) : ν = ν' := by
  have e : (inferInstance : MeasurableSpace (Clock × Clock)) =
      MeasurableSpace.comap values inferInstance := by
    change MeasurableSpace.prod _ _ = MeasurableSpace.comap values (MeasurableSpace.prod _ _)
    have hc : (Subtype.instMeasurableSpace : MeasurableSpace Clock) =
        MeasurableSpace.comap Subtype.val inferInstance := rfl
    rw [MeasurableSpace.prod,MeasurableSpace.prod,MeasurableSpace.comap_sup,hc]
    simp only [MeasurableSpace.comap_comp]
    rfl
  refine Measure.ext fun E hE => ?_
  have hE1 : MeasurableSet[MeasurableSpace.comap values inferInstance] E := e ▸ hE
  obtain ⟨E',hE',rfl⟩ := hE1
  rw [← Measure.map_apply values_meas hE',h,Measure.map_apply values_meas hE']

omit [IsProbabilityMeasure R] in
include hl in
lemma law_of {T : Type*} [MeasurableSpace T] {κ : Measure T} {s : T → Clock × Clock}
    (hs : Measurable s) {g : T → Copies} (hg : MeasurePreserving g κ (R.prod R))
    (h : ∀ᵐ x ∂κ, values (s x) = g x) : MeasurePreserving s κ (μ.prod μ) := by
  refine ⟨hs,law_ext ?_⟩
  rw [Measure.map_map values_meas hs,(values_law hl).map_eq,← hg.map_eq]
  exact Measure.map_congr h

omit [IsProbabilityMeasure R] in
include hC hm hl in
/-- At fixed cuts almost every filling is exact. -/
lemma exact_ae : ∀ᵐ w ∂(μ.prod μ).prod (μ.prod μ),
    fillAt b (view C A (o,w.1)) (values w.2) ∈ At A o := by
  have hT : MeasurableSet {W : Copies | Test (o.1.1-A) (o.2.1-A) W} :=
    test_meas measurable_id measurable_const measurable_const
  have h1 : ∀ᵐ W ∂R.prod R, Test (o.1.1-A) (o.2.1-A) W := by
    rw [← (view_law A hl o).map_eq,ae_map_iff (view_law A hl o).measurable.aemeasurable hT]
    filter_upwards [good_ae hC hm A hl o] with q hq
    have r := view_regular hC A (o,q)
    exact (test_iff (loose_axis r.1) (loose_axis r.2)).mpr (good_view hC hq)
  have h2 := ((hl.refill b).comp ((view_law A hl o).prod (values_law hl))).quasiMeasurePreserving.ae h1
  filter_upwards [h2] with w hw
  have r := view_regular hC A (o,w.1)
  exact (test_iff (loose_refill r.1 w.2.1.2) (loose_refill r.2 w.2.2.2)).mp hw

include hC hm hl in
lemma swap_fixed : MeasurePreserving (fun q => (swap hC A b (o,q)).2) (μ.prod μ) (μ.prod μ) := by
  refine law_of hl ((swap_meas hC hm A b).comp measurable_prodMk_left).snd
    ((back_law A hl o).comp ((hl.exchange b).comp (view_law A hl o))) ?_
  filter_upwards [good_ae hC hm A hl o] with q hq
  obtain ⟨h1,h2,h3⟩ := swap_spec hC (b := b) hq
  rw [values_back hC A h1,h2,h3]
  rfl

include hC hm hl in
lemma fill_fixed : MeasurePreserving (fun w : (Clock × Clock) × (Clock × Clock) =>
    (fill hC A b (o,w.1) w.2).2) ((μ.prod μ).prod (μ.prod μ)) (μ.prod μ) := by
  have hj : Measurable fun w : (Clock × Clock) × (Clock × Clock) => ((o,w.1),w.2) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  refine law_of hl ((fill_meas hC hm A b).comp hj).snd
    ((back_law A hl o).comp ((hl.refill b).comp ((view_law A hl o).prod (values_law hl)))) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (good_ae hC hm A hl o),
    exact_ae hC hm A hl (b := b) o] with w hw he
  obtain ⟨h1,h2,h3⟩ := fill_spec hC (b := b) hw w.2
  rw [values_back hC A h1,h2,h3,fillTo_exact he]
  rfl

/-! ### Random cuts -/

lemma swap_cuts (z : Pairs) : (swap hC A b z).1 = z.1 := by
  by_cases hz : z ∈ Good C A
  · exact (swap_spec hC hz).2.1
  · rw [swap_off hC hz]

lemma fill_cuts (z : Pairs) (v : Clock × Clock) : (fill hC A b z v).1 = z.1 := by
  by_cases hz : z ∈ Good C A
  · exact (fill_spec hC hz v).2.1
  · rw [fill_off hC hz]

include hm hl in
theorem laws (τ : Measure Cut) [IsProbabilityMeasure τ] :
    OperationLaws C A (Good C A) (swap hC A) (fill hC A) μ τ where
  full := (Measure.ae_prod_iff_ae_ae (good_meas hC hm A)).mpr
    (ae_of_all _ fun o => good_ae hC hm A hl o)
  swap_law b := by
    have h := (MeasurePreserving.id (τ.prod τ)).skew_product (μc := μ.prod μ) (μd := μ.prod μ)
      (g := fun o q => (swap hC A b (o,q)).2) (swap_meas hC hm A b).snd
      (ae_of_all _ fun o => (swap_fixed hC hm A hl o).map_eq)
    convert h using 2 with z
    exact Prod.ext (swap_cuts hC A z) rfl
  fill_law b := by
    have hj : Measurable fun w : (Cut × Cut) × ((Clock × Clock) × (Clock × Clock)) =>
        ((w.1,w.2.1),w.2.2) :=
      (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
    have h := (MeasurePreserving.id (τ.prod τ)).skew_product (μc := (μ.prod μ).prod (μ.prod μ))
      (μd := μ.prod μ) (g := fun o w => (fill hC A b (o,w.1) w.2).2)
      ((fill_meas hC hm A b).comp hj).snd
      (ae_of_all _ fun o => (fill_fixed hC hm A hl o).map_eq)
    convert h.comp (measurePreserving_prodAssoc (τ.prod τ) (μ.prod μ) (μ.prod μ)) using 1
    funext z
    exact Prod.ext (fill_cuts hC A z.1 z.2) rfl
  fresh b := by
    have hv : Measurable fun w : Pairs × (Clock × Clock) => fillAt b (view C A w.1) (values w.2) :=
      (fillAt_meas b).comp (((view_meas hm A).comp measurable_fst).prodMk
        (values_meas.comp measurable_snd))
    have hs : MeasurableSet {w : Pairs × (Clock × Clock) | w.1 ∈ Good C A ∧
        fillAt b (view C A w.1) (values w.2) ∈ At A w.1.1} := by
      refine ((good_meas hC hm A).preimage measurable_fst).inter
        (at_meas A hv measurable_fst.fst fun w => ?_)
      have r := view_regular hC A w.1
      exact ⟨loose_refill r.1 w.2.1.2,loose_refill r.2 w.2.2.2⟩
    have hj : Measurable fun w : (Cut × Cut) × ((Clock × Clock) × (Clock × Clock)) =>
        ((w.1,w.2.1),w.2.2) :=
      (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
    have h : ∀ᵐ w ∂(τ.prod τ).prod ((μ.prod μ).prod (μ.prod μ)), (w.1,w.2.1) ∈ Good C A ∧
        fillAt b (view C A (w.1,w.2.1)) (values w.2.2) ∈ At A w.1 := by
      refine (Measure.ae_prod_iff_ae_ae (hs.preimage hj)).mpr (ae_of_all _ fun o => ?_)
      exact (Measure.quasiMeasurePreserving_fst.ae (good_ae hC hm A hl o)).and
        (exact_ae hC hm A hl o)
    have h' := (measurePreserving_prodAssoc (τ.prod τ) (μ.prod μ)
      (μ.prod μ)).quasiMeasurePreserving.ae h
    filter_upwards [h'] with w ⟨h1,h2⟩
    exact (fill_spec hC h1 w.2).2.2.trans (fillTo_exact h2)

end TetrominoDeposition.Exchange.Ops
