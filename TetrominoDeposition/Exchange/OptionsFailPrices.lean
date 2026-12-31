/-
Le Chen. The part with no model: prices read outside the cylinder are put into
the failure test. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsFailTarget
public import TetrominoDeposition.Exchange.OptionsFill
public import TetrominoDeposition.Exchange.OptionsNestedModelTarget
import TetrominoDeposition.Shells.AxisShift.Quiet
import TetrominoDeposition.Shells.CuttingPlanarity.Closure
import TetrominoDeposition.Shells.Diameter.SpliceCut
import TetrominoDeposition.Shells.Diameter.Association

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal

namespace TetrominoDeposition.Exchange

open Cell (AxisZ)
open Graphical (Counts)
open Shells

/-- One finite price for each pair of end sites, or none. -/
def pairPrice (f : ℤ → ℤ → WithBot ℝ) : Price := fun i k s => f i k = ↑s

/-- `Interior.Fail` for any prices of the pairs of ends. -/
def PriceFail (a t y W w b h l : ℝ) (f : Price) (X : AxisZ) : Prop :=
  ∃ p q, (Contender (Interior.Confined a t y W X) f b p ∧ p.Confined none (siteWindow y w)) ∧
    (Contender (Interior.Confined a t y W X) f b q ∧ q.Confined none (siteWindow y w)) ∧
    ¬ (p.Close q none h ∧ Interior.MeetIn a t l p q)

namespace FailPrices

variable {α : unitInterval} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Cell.Bits}

/-- For two safe systems without launches at the ends the event sees only the filling. -/
lemma plug_safe {ι : Type*} {lo hi : ℝ} (hab : lo ≤ hi) {F : Set ℤ} {A : Set (ι × AxisZ)}
    (hloc : ∀ r, (Diameter.Region.mk lo hi F).Local fun X => (r,X) ∈ A)
    {r : AxisZ → ι} (hro : OffBox lo hi F r) {g : AxisZ → ℝ≥0∞} {X Y : AxisZ}
    (hgo : g (fillBox lo hi F X Y) = g X) (h : Safe X Y) (h1 : ∀ z, ¬ Launch X lo z ∧ ¬ Launch X hi z)
    (h2 : ∀ z, ¬ Launch Y lo z ∧ ¬ Launch Y hi z) :
    g (fillBox lo hi F X Y) * A.indicator 1 (r (fillBox lo hi F X Y),fillBox lo hi F X Y) =
      g X * A.indicator 1 (r X,Y) := by
  classical
  rw [hgo,hro.fill hab h]
  congr 1
  have e : (r X,fillBox lo hi F X Y) ∈ A ↔ (r X,Y) ∈ A := by
    refine Eq.to_iff (hloc _ _ _ (fill_safe lo hi F h) h.right fun t ht z hz => ?_)
    rw [fill_launch hab F h]
    by_cases hin : t ∈ Ioo lo hi
    · rw [ite_eq_left ⟨inSpan_of hin,hz⟩]
    · have ht' : t = lo ∨ t = hi := by
        by_contra! hn
        exact hin ⟨lt_of_le_of_ne ht.1 hn.1.symm,lt_of_le_of_ne ht.2 hn.2⟩
      rcases ht' with rfl | rfl <;> split_ifs <;> simp [h1 z,h2 z]
  simp only [indicator_apply,e,Pi.one_apply]

/-- A function of the clocks outside the box does not see new clocks in it. -/
lemma blind (h : MarkedClocks α P N B) {lo hi : ℝ} (hab : lo ≤ hi) {F : Set ℤ}
    {g : AxisZ → ℝ≥0∞} (hg : Measurable g) (hgo : OffBox lo hi F g) :
    Blind ((P.map (Cell.stored N B)).prod (P.map (Cell.stored N B))) lo hi F g := by
  have := Cell.stored_prob h
  have e := fillBox_law h lo hi F
  have e1 := sample_law h
  have e2 := e1.prod e1
  have hs := measurableSet_eq_fun (hg.comp e.measurable) (hg.comp measurable_fst)
  unfold Blind
  rw [← e2.map_eq]
  refine (ae_map_iff e2.measurable.aemeasurable hs).mpr ?_
  filter_upwards [safe_ae h] with w hw
  exact hgo.fill hab hw

/-- A price vector read outside the box is put into an event that reads the box. -/
lemma plug {ι : Type*} [MeasurableSpace ι] (h : MarkedClocks α P N B) {lo hi : ℝ} (hab : lo ≤ hi)
    {F : Set ℤ} {A : Set (ι × AxisZ)} (hA : MeasurableSet A)
    (hloc : ∀ r, (Diameter.Region.mk lo hi F).Local fun X => (r,X) ∈ A) {c : ℝ≥0∞}
    {r : AxisZ → ι} (hr : Measurable r) (hro : OffBox lo hi F r)
    {g : AxisZ → ℝ≥0∞} (hg : Measurable g)
    (hgo : Blind ((P.map (Cell.stored N B)).prod (P.map (Cell.stored N B))) lo hi F g) :
    let Q := P.map (Cell.stored N B)
    let μ := Q.prod Q
    (∀ r, μ {X | (r,X) ∈ A} ≤ c) →
      ∫⁻ X, g X * A.indicator 1 (r X,X) ∂μ ≤ c * ∫⁻ X, g X ∂μ := by
  intro Q μ hb
  have := Cell.stored_prob h
  have e := fillBox_law h lo hi F
  have hi1 : Measurable (A.indicator (1 : ι × AxisZ → ℝ≥0∞)) := measurable_one.indicator hA
  have hf : Measurable fun X => g X * A.indicator 1 (r X,X) :=
    hg.mul (hi1.comp (hr.prodMk measurable_id))
  have hf2 : Measurable fun w : AxisZ × AxisZ => g w.1 * A.indicator 1 (r w.1,w.2) :=
    (hg.comp measurable_fst).mul (hi1.comp ((hr.comp measurable_fst).prodMk measurable_snd))
  have hae : ∀ᵐ w ∂μ.prod μ, g (fillBox lo hi F w.1 w.2) *
      A.indicator 1 (r (fillBox lo hi F w.1 w.2),fillBox lo hi F w.1 w.2) =
        g w.1 * A.indicator 1 (r w.1,w.2) := by
    have e1 := sample_law h
    have e2 := e1.prod e1
    have hs := measurableSet_eq_fun (hf.comp e.measurable) hf2
    rw [← e2.map_eq]
    refine (ae_map_iff e2.measurable.aemeasurable hs).mpr ?_
    have q1 := (AxisShift.quiet_pair h lo).and (AxisShift.quiet_pair h hi)
    filter_upwards [safe_ae h,e2.quasiMeasurePreserving.ae hgo,
      (Measure.quasiMeasurePreserving_fst (μ := P.prod P) (ν := P.prod P)).ae q1,
      (Measure.quasiMeasurePreserving_snd (μ := P.prod P) (ν := P.prod P)).ae q1] with w hw k0 k1 k2
    exact plug_safe hab hloc hro k0 hw (fun z => ⟨k1.1.2 z,k1.2.2 z⟩) fun z => ⟨k2.1.2 z,k2.2.2 z⟩
  calc ∫⁻ X, g X * A.indicator 1 (r X,X) ∂μ
      = ∫⁻ w, g w.1 * A.indicator 1 (r w.1,w.2) ∂μ.prod μ := by
        rw [← e.lintegral_comp hf]; exact lintegral_congr_ae hae
    _ = ∫⁻ X, ∫⁻ Y, g X * A.indicator 1 (r X,Y) ∂μ ∂μ := lintegral_prod _ hf2.aemeasurable
    _ ≤ ∫⁻ X, g X * c ∂μ := by
        refine lintegral_mono fun X => ?_
        have hs : Measurable fun Y => A.indicator (1 : ι × AxisZ → ℝ≥0∞) (r X,Y) :=
          hi1.comp measurable_prodMk_left
        rw [lintegral_const_mul _ hs]
        refine mul_le_mul' le_rfl ?_
        have := lintegral_indicator_one (μ := μ) (measurable_prodMk_left (x := r X) hA)
        exact this.le.trans (hb _)
    _ = _ := by rw [lintegral_mul_const _ hg,mul_comm]

/-- The scores do not change with prices that agree at the ends of the paths. -/
lemma contender_congr {Q : History → Prop} {f f' : Price} {b : ℝ} {p : History}
    (h : ∀ p, Q p → ∀ s, f p.start p.finish s ↔ f' p.start p.finish s) :
    Contender Q f b p ↔ Contender Q f' b p := by
  have e : Scores Q f = Scores Q f' := by
    funext p s
    refine propext (and_congr_right fun hp => exists_congr fun u => ?_)
    rw [h p hp u]
  unfold Contender Slack Maximum
  rw [e]

lemma ends_mem {a t y W : ℝ} {X : AxisZ} (hX : RegularAxis X) {p : History}
    (hp : Interior.Confined a t y W X p) :
    p.start ∈ siteWindow y W ∧ p.finish ∈ siteWindow y W := by
  have hv := hp.1.1
  have h1 := hp.2 _ ⟨hv.1,le_rfl,hv.2.2.1⟩
  have h2 := hp.2 _ ⟨hv.2.1,hv.2.2.1,le_rfl⟩
  rw [← Diameter.splice_start (cuttingPlanarity _ hX).1 hv] at h1
  exact ⟨h1,h2⟩

/-- The pairs of sites with a finite price. -/
def offered (J : Finset ℤ) (f : AxisZ → ℤ → ℤ → WithBot ℝ) (X : AxisZ) : Finset (ℤ × ℤ) := by
  classical exact (J ×ˢ J).filter fun i => f X i.1 i.2 ≠ ⊥

def ends (s : Finset (ℤ × ℤ)) (j : Fin s.card) : ℤ × ℤ := s.equivFin.symm j

def vector (f : AxisZ → ℤ → ℤ → WithBot ℝ) (s : Finset (ℤ × ℤ)) (X : AxisZ)
    (j : Fin s.card) : ℝ := (f X (ends s j).1 (ends s j).2).unbotD 0

lemma bot_meas {f : AxisZ → WithBot ℝ} (h : ∀ c : ℝ, MeasurableSet {X | (c : WithBot ℝ) ≤ f X}) :
    MeasurableSet {X | f X ≠ ⊥} := by
  have e : {X | f X ≠ ⊥} = ⋃ n : ℕ, {X | ((-(n:ℝ) : ℝ) : WithBot ℝ) ≤ f X} := by
    ext X
    simp only [mem_ofPred_eq,mem_iUnion]
    constructor
    · intro hn
      obtain ⟨u,hu⟩ := WithBot.ne_bot_iff_exists.mp hn
      obtain ⟨n,hn⟩ := exists_nat_ge (-u)
      exact ⟨n,by rw [← hu]; exact WithBot.coe_le_coe.mpr (by linarith)⟩
    · rintro ⟨n,hn⟩ hb
      rw [hb] at hn
      exact WithBot.coe_ne_bot (le_bot_iff.mp hn)
  rw [e]
  exact MeasurableSet.iUnion fun n => h _

lemma unbot_meas {f : AxisZ → WithBot ℝ}
    (h : ∀ c : ℝ, MeasurableSet {X | (c : WithBot ℝ) ≤ f X}) :
    Measurable fun X => (f X).unbotD 0 := by
  refine measurable_of_Ici fun c => ?_
  have e : (fun X => (f X).unbotD 0) ⁻¹' Ici c =
      {X | (c : WithBot ℝ) ≤ f X} ∪ ({X | f X ≠ ⊥}ᶜ ∩ {_X | c ≤ 0}) := by
    ext X
    simp only [mem_preimage,mem_Ici,mem_union,mem_ofPred_eq,mem_inter_iff,mem_compl_iff,not_not]
    by_cases hb : f X = ⊥
    · simp [hb]
    · obtain ⟨u,hu⟩ := WithBot.ne_bot_iff_exists.mp hb
      simp [← hu]
  rw [e]
  exact (h c).union ((bot_meas h).compl.inter (MeasurableSet.const _))

lemma offered_meas {J : Finset ℤ} {f : AxisZ → ℤ → ℤ → WithBot ℝ}
    (h : ∀ i ∈ J, ∀ k ∈ J, ∀ c : ℝ, MeasurableSet {X | (c : WithBot ℝ) ≤ f X i k})
    (s : Finset (ℤ × ℤ)) : MeasurableSet {X | offered J f X = s} := by
  classical
  have e : {X | offered J f X = s} = ⋂ i : ℤ × ℤ,
      {X | (i ∈ J ×ˢ J ∧ f X i.1 i.2 ≠ ⊥) ↔ i ∈ s} := by
    ext X
    simp only [mem_ofPred_eq,mem_iInter,offered,Finset.ext_iff,Finset.mem_filter]
  rw [e]
  refine MeasurableSet.iInter fun i => ?_
  by_cases hi : i ∈ J ×ˢ J
  · have hm := bot_meas (h i.1 (Finset.mem_product.mp hi).1 i.2 (Finset.mem_product.mp hi).2)
    by_cases hs : i ∈ s
    · convert hm using 1
      ext X
      simp only [mem_ofPred_eq,hi,hs,true_and,iff_true]
    · convert hm.compl using 1
      ext X
      simp only [mem_ofPred_eq,mem_compl_iff,hi,hs,true_and,iff_false]
  · simp only [hi,false_and]
    exact MeasurableSet.const _

/-- At the sites of the cylinder the prices are the vector of the finite ones. -/
lemma vector_iff {J : Finset ℤ} {f : AxisZ → ℤ → ℤ → WithBot ℝ} {X : AxisZ} {i k : ℤ}
    (hi : i ∈ J) (hk : k ∈ J) (u : ℝ) : pairPrice (f X) i k u ↔
      Pairs (ends (offered J f X)) (vector f (offered J f X) X) i k u := by
  classical
  constructor
  · intro h
    have hm : (i,k) ∈ offered J f X := by
      simp only [offered,Finset.mem_filter,Finset.mem_product]
      exact ⟨⟨hi,hk⟩,by rw [show f X i k = ↑u from h]; exact WithBot.coe_ne_bot⟩
    refine ⟨(offered J f X).equivFin ⟨_,hm⟩,by simp [ends],?_⟩
    simp only [vector,ends,Equiv.symm_apply_apply]
    rw [show f X i k = ↑u from h]; rfl
  · rintro ⟨j,he,rfl⟩
    have hm : ends (offered J f X) j ∈ offered J f X := ((offered J f X).equivFin.symm j).2
    have h2 : f X (ends (offered J f X) j).1 (ends (offered J f X) j).2 ≠ ⊥ :=
      (Finset.mem_filter.mp hm).2
    change f X i k = _
    unfold vector
    rw [show f X i k = f X (ends (offered J f X) j).1 (ends (offered J f X) j).2 by rw [he]]
    obtain ⟨u,hu⟩ := WithBot.ne_bot_iff_exists.mp h2
    rw [← hu]; rfl

end FailPrices

open FailPrices in
/-- Prices read outside the cylinder are put into the failure test. The event contains
the failures for these prices, and has conditional probability at most τ given the
clocks outside, as a bound for every weight which does not see the cylinder. -/
theorem fail_given {α : unitInterval} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Cell.Bits} (h : MarkedClocks α P N B)
    {a t y W w b d l τ : ℝ} (ht : 0 ≤ t) (f : AxisZ → ℤ → ℤ → WithBot ℝ)
    (hf : ∀ i ∈ siteWindow y W, ∀ k ∈ siteWindow y W,
      (∀ c : ℝ, MeasurableSet {X | (c : WithBot ℝ) ≤ f X i k}) ∧
      OffBox a (a+t) (siteWindow y W) fun X => f X i k) :
    let Q := P.map (Cell.stored N B)
    let μ := Q.prod Q
    (∀ (m : ℕ) (ends : Fin m → ℤ × ℤ), Covered μ a t y W w b d l τ ends) →
    ∃ T : Set AxisZ, MeasurableSet T ∧
      (∀ X, RegularAxis X → PriceFail a t y W w b d l (pairPrice (f X)) X → X ∈ T) ∧
      ∀ g : AxisZ → ℝ≥0∞, Measurable g → Blind μ a (a+t) (siteWindow y W) g →
        ∫⁻ X, g X * T.indicator 1 X ∂μ ≤ ENNReal.ofReal τ * ∫⁻ X, g X ∂μ := by
  classical
  intro Q μ hc
  have := Cell.stored_prob h
  have hab : a ≤ a+t := by linarith
  let J : Finset ℤ := (Diameter.site_finite y W).toFinset
  have hJ : ∀ i, i ∈ J ↔ i ∈ siteWindow y W := fun i => (Diameter.site_finite y W).mem_toFinset
  have hfm : ∀ i ∈ J, ∀ k ∈ J, ∀ c : ℝ, MeasurableSet {X | (c : WithBot ℝ) ≤ f X i k} :=
    fun i hi k hk => (hf i ((hJ i).mp hi) k ((hJ k).mp hk)).1
  have hfo : ∀ i ∈ J, ∀ k ∈ J, OffBox a (a+t) (siteWindow y W) fun X => f X i k :=
    fun i hi k hk => (hf i ((hJ i).mp hi) k ((hJ k).mp hk)).2
  choose A hA hfail hloc hb using fun s : Finset (ℤ × ℤ) => hc s.card (ends s)
  let V := (J ×ˢ J).powerset
  let T := ⋃ s ∈ V, {X | offered J f X = s} ∩ {X | (vector f s X,X) ∈ A s}
  have hsub : ∀ s ∈ V, ∀ j, (ends s j).1 ∈ J ∧ (ends s j).2 ∈ J := fun s hs j =>
    Finset.mem_product.mp (Finset.mem_powerset.mp hs (s.equivFin.symm j).2)
  have hv : ∀ s ∈ V, Measurable (vector f s) := fun s hs => Measurable.of_eval fun j =>
    unbot_meas (hfm _ (hsub s hs j).1 _ (hsub s hs j).2)
  have hvo : ∀ s ∈ V, OffBox a (a+t) (siteWindow y W) (vector f s) := fun s hs X Y hX hY he => by
    funext j
    exact congrArg (WithBot.unbotD 0) (hfo _ (hsub s hs j).1 _ (hsub s hs j).2 X Y hX hY he)
  have hoo : OffBox a (a+t) (siteWindow y W) (offered J f) := fun X Y hX hY he => by
    unfold offered
    refine Finset.filter_congr fun i hi => ?_
    have := hfo _ (Finset.mem_product.mp hi).1 _ (Finset.mem_product.mp hi).2 X Y hX hY he
    simp only at this
    rw [this]
  have hvm : ∀ X, offered J f X ∈ V := fun X => Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  refine ⟨T,?_,fun X hX hF => ?_,fun g hg hgo => ?_⟩
  · exact Finset.measurableSet_biUnion _ fun s hs => (offered_meas hfm s).inter
      (((hv s hs).prodMk measurable_id) (hA s))
  · have hP : ∀ p, Interior.Confined a t y W X p → ∀ u, pairPrice (f X) p.start p.finish u ↔
        Pairs (ends (offered J f X)) (vector f (offered J f X) X) p.start p.finish u :=
      fun p hp u => vector_iff ((hJ _).mpr (ends_mem hX hp).1) ((hJ _).mpr (ends_mem hX hp).2) u
    obtain ⟨p,q,hp,hq,hn⟩ := hF
    exact mem_iUnion₂.mpr ⟨_,hvm X,rfl,hfail _ X hX _
      ⟨p,q,⟨(contender_congr hP).mp hp.1,hp.2⟩,⟨(contender_congr hP).mp hq.1,hq.2⟩,hn⟩⟩
  · let G := fun (s : Finset (ℤ × ℤ)) X => if offered J f X = s then g X else 0
    have hGm : ∀ s, Measurable (G s) := fun s =>
      Measurable.ite (offered_meas hfm s) hg measurable_const
    have hGo : ∀ s, Blind μ a (a+t) (siteWindow y W) (G s) := fun s => by
      have h1 : Blind μ a (a+t) (siteWindow y W) fun X => if offered J f X = s then 1 else 0 :=
        blind h hab (Measurable.ite (offered_meas hfm s) measurable_const measurable_const)
          fun X Y hX hY he => by simp only [hoo X Y hX hY he]
      have hG1 : ∀ X, G s X = (if offered J f X = s then 1 else 0) * g X := fun X => by
        simp only [G]; split_ifs <;> simp
      filter_upwards [hgo,h1] with w hw hw1
      rw [hG1,hG1,hw,hw1]
    have hsum : ∀ X, ∑ s ∈ V, G s X = g X := fun X => by
      simp only [G]
      rw [Finset.sum_ite_eq,ite_eq_left (hvm X)]
    have hle : ∀ X, g X * T.indicator 1 X ≤
        ∑ s ∈ V, G s X * (A s).indicator 1 (vector f s X,X) := by
      intro X
      by_cases hX : X ∈ T
      · obtain ⟨s,hs,h1,h2⟩ := mem_iUnion₂.mp hX
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => zero_le) hs)
        have h1' : offered J f X = s := h1
        have h2' : (vector f s X,X) ∈ A s := h2
        simp [G,h1',h2',hX]
      · simp [hX]
    calc ∫⁻ X, g X * T.indicator 1 X ∂μ
        ≤ ∫⁻ X, ∑ s ∈ V, G s X * (A s).indicator 1 (vector f s X,X) ∂μ := lintegral_mono hle
      _ = ∑ s ∈ V, ∫⁻ X, G s X * (A s).indicator 1 (vector f s X,X) ∂μ :=
          lintegral_finsetSum _ fun s hs => (hGm s).mul
            ((measurable_one.indicator (hA s)).comp ((hv s hs).prodMk measurable_id))
      _ ≤ ∑ s ∈ V, ENNReal.ofReal τ * ∫⁻ X, G s X ∂μ := Finset.sum_le_sum fun s hs =>
          plug h hab (hA s) (hloc s) (hv s hs) (hvo s hs) (hGm s) (hGo s) fun r => by
            rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (hb s r)
      _ = ENNReal.ofReal τ * ∫⁻ X, g X ∂μ := by
          rw [← Finset.mul_sum,← lintegral_finsetSum _ fun s _ => hGm s]
          simp only [hsum]

end TetrominoDeposition.Exchange
