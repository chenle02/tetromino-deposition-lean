/-
Le Chen. The change of the clocks. One of finitely many collections of disjoint boxes is
chosen at random and its sampled additions are applied. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Shared
public import TetrominoDeposition.Shells.Insertion.Proof

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open Diameter (Region)
open Insertion

universe v

variable {I : Type} [Fintype I] {read : Reader} {k : Request → Rule} {r : I → Request}
  {o : I → Origin} {Q : Region} {J : Finset I} {u : Seeds I}

/-- The collection is a random finite set of indices, with all its subsets measurable. -/
instance collections : MeasurableSpace (Finset I) := ⊤

instance seeds_prob : IsProbabilityMeasure (uniforms I) := by
  unfold uniforms
  infer_instance

/-- The draw can be applied: proper codes, no added point at time zero, and no two
launches at one time in the result. -/
def Applies (read : Reader) (k : Request → Rule) (r : I → Request) (o : I → Origin)
    (J : Finset I) (X : AxisZ) (u : Seeds I) : Prop :=
  SimpleCounts (changed read k r o J (X,u)) ∧
    ∀ i, Proper (r i).band (draw read k r o X u i) ∧
      (i ∈ J → Avoids (o i) 0 (draw read k r o X u i))

/-- The additions on J can be made at once: proper codes, nothing at time zero, and
different times. This reads the draw only. -/
def Sound (r : I → Request) (o : I → Origin) (J : Finset I) (d : I → Code) : Prop :=
  (∀ i, Proper (r i).band (d i)) ∧ (∀ i ∈ J, Avoids (o i) 0 (d i)) ∧
    ∀ i ∈ J, ∀ j ∈ J, ∀ t z w, Added (o i) (d i) t z → Added (o j) (d j) t w → i = j ∧ z = w

/-- The points added on the collection J, inside Q. There are none for an unsound draw. -/
def points (Q : Region) (read : Reader) (k : Request → Rule) (r : I → Request)
    (o : I → Origin) (X : Clock) (x : Seeds I × Finset I) : Set (ℝ × Tag) :=
  {p | Sound r o x.2 (draw read k r o X.1 x.1) ∧
    (∃ i ∈ x.2, Added (o i) (draw read k r o X.1 x.1 i) p.1 p.2) ∧
    p.1 ∈ Ioo Q.lo Q.hi ∧ p.2.1 ∈ Q.sites}

omit [Fintype I] in
theorem applies_iff {X : AxisZ} (hx : RegularAxis X) :
    Applies read k r o J X u ↔ Sound r o J (draw read k r o X u) ∧
      ∀ i ∈ J, ∀ t z, Added (o i) (draw read k r o X u i) t z → ∀ w, ¬ Launch X t w := by
  constructor
  · intro h
    have hd (i : I) := (h.2 i).1
    have hz (i) (hi : i ∈ J) := (h.2 i).2 hi
    have hu (i) (hi : i ∈ J) (t z) (hp : Added (o i) (draw read k r o X u i) t z) :=
      simple_update hx h.1 hi (by rintro rfl; exact hz i hi z hp) hp
    refine ⟨⟨hd,hz,fun i hi j hj t z w hp hw => ?_⟩,fun i hi t z hp => (hu i hi t z hp).1⟩
    obtain rfl := (hu i hi t z hp).2 j hj w hw
    have he := proper_tag (hd i) hp hw
    have he' : z.1-(o i).2 = w.1-(o i).2 := (Prod.ext_iff.mp he).1
    have hb : z.2 = w.2 := (Prod.ext_iff.mp he).2
    exact ⟨rfl,Prod.ext (by omega) hb⟩
  · intro ⟨⟨hd,hz,hs⟩,hc⟩
    refine ⟨simple_regular (plant_collection hx hd fun i hi t z hp => ?_).1,
      fun i => ⟨hd i,hz i⟩⟩
    exact ⟨by rintro rfl; exact hz i hi z hp,added_inside (hd i) hp,hc i hi t z hp,
      fun j hj w hw => hs i hi j hj t z w hp hw⟩

omit [Fintype I] in
theorem Applies.adds {X : AxisZ} (hx : RegularAxis X) (h : Applies read k r o J X u) :
    RegularAxis (changed read k r o J (X,u)) ∧
    (∀ i ∈ J, ∀ t z, Added (o i) (draw read k r o X u i) t z →
      (∀ w, ¬ Launch X t w) ∧ Inside (r i).band (o i) t z.1) ∧
    ∀ t z, Launch (changed read k r o J (X,u)) t z ↔
      Launch X t z ∨ ∃ i ∈ J, Added (o i) (draw read k r o X u i) t z := by
  obtain ⟨⟨hd,hz,hs⟩,hc⟩ := (applies_iff hx).mp h
  have hu : ∀ i ∈ J, ∀ t z, Added (o i) (draw read k r o X u i) t z →
      t ≠ 0 ∧ Inside (r i).band (o i) t z.1 ∧ (∀ w, ¬ Launch X t w) ∧
      ∀ j ∈ J, ∀ w, Added (o j) (draw read k r o X u j) t w → i = j ∧ z = w :=
    fun i hi t z hp => ⟨by rintro rfl; exact hz i hi z hp,added_inside (hd i) hp,hc i hi t z hp,
      fun j hj w hw => hs i hi j hj t z w hp hw⟩
  obtain ⟨h₁,h₂⟩ := plant_collection hx hd hu
  exact ⟨h₁,fun i hi t z hz => ⟨(hu i hi t z hz).2.2.1,(hu i hi t z hz).2.1⟩,h₂⟩

open scoped Classical in
/-- The change. It does nothing when the draw cannot be applied. -/
def act (read : Reader) (k : Request → Rule) (r : I → Request) (o : I → Origin)
    (X : Clock) (x : Seeds I × Finset I) : Clock :=
  if h : Applies read k r o x.2 X.1 x.1 then ⟨_,(h.adds X.2).1⟩ else X

omit [Fintype I] in
theorem Applies.act {X : Clock} (h : Applies read k r o J X.1 u) :
    (act read k r o X (u,J)).1 = changed read k r o J (X.1,u) := by
  rw [Lines.act,dite_eq_left h]

omit [Fintype I] in
theorem act_stay {X : Clock} (h : ¬ Applies read k r o J X.1 u) :
    Lines.act read k r o X (u,J) = X := by
  rw [Lines.act,dite_eq_right h]

omit [Fintype I] in
theorem Applies.act_adds (hQ : ∀ i t y, Inside (r i).band (o i) t y →
      t ∈ Ioo Q.lo Q.hi ∧ y ∈ Q.sites) {X : Clock} (h : Applies read k r o J X.1 u) :
    Adds (points Q read k r o X (u,J)) X (Lines.act read k r o X (u,J)) := by
  obtain ⟨-,h₁,h₂⟩ := h.adds X.2
  have hs := ((applies_iff X.2).mp h).1
  refine ⟨fun p ⟨_,⟨i,hi,hp⟩,_⟩ => (h₁ i hi _ _ hp).1,fun t z => ?_⟩
  rw [h.act,h₂]
  refine or_congr_right ⟨fun ⟨i,hi,hp⟩ => ⟨hs,⟨i,hi,hp⟩,hQ i _ _ (h₁ i hi _ _ hp).2⟩,
    fun hp => hp.2.1⟩

theorem applies_meas (hs : Sampling.{v} read k r) (o : I → Origin) (J : Finset I) :
    MeasurableSet {w : AxisZ × Seeds I | Applies read k r o J w.1 w.2} := by
  have h₁ : Measurable (fun w : AxisZ × Seeds I => changed read k r o J w) :=
    (hs.2.2.1 J).2.comp (measurable_prodMk_left (x := o))
  have h₂ (i : I) : Measurable (fun w : AxisZ × Seeds I => draw read k r o w.1 w.2 i) :=
    (hs.1.comp (measurable_prodMk_left (x := o))).eval (a := i)
  have h₃ : MeasurableSet {w : AxisZ × Seeds I | ∀ i, Proper (r i).band (draw read k r o w.1 w.2 i) ∧
      (i ∈ J → Avoids (o i) 0 (draw read k r o w.1 w.2 i))} :=
    Graphical.test_forall fun i => ((proper_meas _).preimage (h₂ i)).inter
      (Graphical.test_imp (Graphical.test_const _) ((avoids_meas _ _).preimage (h₂ i)))
  exact (simple_meas.preimage h₁).inter h₃

theorem act_at_meas (hs : Sampling.{v} read k r) (o : I → Origin) (J : Finset I) :
    Measurable (fun w : Clock × Seeds I => act read k r o w.1 (w.2,J)) := by
  classical
  have hv : Measurable (fun w : Clock × Seeds I => (w.1.1,w.2)) :=
    (measurable_subtypeVal.comp measurable_fst).prodMk measurable_snd
  have h₁ : Measurable (fun w : AxisZ × Seeds I => changed read k r o J w) :=
    (hs.2.2.1 J).2.comp (measurable_prodMk_left (x := o))
  refine measurable_comap_iff.mpr ?_
  have he : Subtype.val ∘ (fun w : Clock × Seeds I => act read k r o w.1 (w.2,J)) =
      fun w => if Applies read k r o J w.1.1 w.2 then changed read k r o J (w.1.1,w.2)
        else w.1.1 := by
    funext w
    by_cases h : Applies read k r o J w.1.1 w.2
    · rw [ite_eq_left h]
      exact h.act
    · rw [ite_eq_right h]
      change (act read k r o w.1 (w.2,J)).1 = _
      rw [act,dite_eq_right h]
  rw [he]
  exact Measurable.ite ((applies_meas hs o J).preimage hv) (h₁.comp hv) hv.fst

theorem act_meas (hs : Sampling.{v} read k r) (o : I → Origin) :
    Measurable (uncurry (act read k r o)) := by
  have h : Measurable (fun w : (Clock × Seeds I) × Finset I =>
      act read k r o w.1.1 (w.1.2,w.2)) :=
    measurable_from_prod_countable_left fun J => act_at_meas hs o J
  have hg : Measurable (fun w : Clock × Seeds I × Finset I => ((w.1,w.2.1),w.2.2)) :=
    (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
  have he : uncurry (act read k r o) = (fun w : (Clock × Seeds I) × Finset I =>
      act read k r o w.1.1 (w.1.2,w.2)) ∘ fun w => ((w.1,w.2.1),w.2.2) := by
    funext ⟨X,u,J⟩
    simp only [uncurry,comp_apply]
  rw [he]
  exact h.comp hg

private theorem code_finite (o : Origin) (d : Code) :
    {p : ℝ × Tag | Added o d p.1 p.2}.Finite := by
  refine ((finite_Iio d.1).image fun n =>
    ((d.2 n).1+o.1,((d.2 n).2.1+o.2,(d.2 n).2.2))).subset ?_
  rintro ⟨t,z⟩ ⟨n,hn,he⟩
  refine ⟨n,hn,?_⟩
  simp only [he,sub_add_cancel]

theorem act_change (hs : Sampling.{v} read k r) (he : Extraction read)
    (hr : ∀ i, 0 < (r i).band.span) (hQ : ∀ i t y, Inside (r i).band (o i) t y →
      t ∈ Ioo Q.lo Q.hi ∧ y ∈ Q.sites) :
    Change Q (points Q read k r o) (act read k r o) := by
  refine ⟨act_meas hs o,fun X Y h x => ?_,fun X x => ⟨?_,fun p hp => hp.2.2⟩,?_,?_,?_⟩
  · have hc (i : I) : read (r i).band (o i) X.1 = read (r i).band (o i) Y.1 := by
      have hp := (he (r i).band (hr i)).2 (o i)
      refine Common.proper_ext (hp X.1 X.2).1 (hp Y.1 Y.2).1 fun t z => ?_
      have hg (Z : Clock) : Holds (read (r i).band (o i) Z.1) t z ↔
          Added (o i) (read (r i).band (o i) Z.1) (t+(o i).1) (z.1+(o i).2,z.2) := by
        simp only [Added,add_sub_cancel_right]
      rw [hg X,hg Y,Split.added_read he (hr i) X.2,Split.added_read he (hr i) Y.2]
      refine and_congr_right fun hi => ?_
      obtain ⟨h₁,h₂⟩ := hQ i _ _ hi
      exact h _ (Ioo_subset_Icc_self h₁) _ h₂
    have hd : draw read k r o X.1 = draw read k r o Y.1 := by
      funext u i
      simp only [draw,hc]
    simp only [points,hd]
  · refine (x.2.finite_toSet.biUnion fun i _ =>
      code_finite (o i) (draw read k r o X.1 x.1 i)).subset ?_
    rintro p ⟨_,⟨i,hi,hp⟩,_⟩
    exact mem_biUnion (show i ∈ (x.2 : Set I) from hi) hp
  · rintro X x ⟨t,z⟩ ⟨hs,⟨i,hi,hp⟩,_⟩ ⟨s,w⟩ ⟨_,⟨j,hj,hq⟩,_⟩ rfl
    exact Prod.ext rfl (hs.2.2 i hi j hj _ z w hp hq).2
  · intro X x h
    by_cases hs : Sound r o x.2 (draw read k r o X.1 x.1)
    · refine Applies.act_adds hQ ((applies_iff X.2).mpr ⟨hs,fun i hi t z hp => ?_⟩)
      exact h (t,z) ⟨hs,⟨i,hi,hp⟩,hQ i _ _ (added_inside (hs.1 i) hp)⟩
    · have hn : ¬ Applies read k r o x.2 X.1 x.1 := fun h => hs ((applies_iff X.2).mp h).1
      have he : act read k r o X x = X := act_stay hn
      rw [he]
      exact ⟨h,fun t z => (or_iff_left fun hp => hs hp.1).symm⟩
  · rintro X x ⟨p,hp,z,hz⟩
    exact act_stay fun h => (Applies.act_adds hQ h).1 p hp z hz

section Law

variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {f : Ω → AxisZ} {μ : Measure AxisZ} [IsProbabilityMeasure μ] {θ : Measure Clock}

theorem applies_ae (hf : FiniteChanges.{v} P f μ read k r) (hp : MeasurePreserving f P μ)
    (hθ : θ.map Subtype.val = μ) (hc : Compatible r o J) :
    ∀ᵐ w ∂θ.prod (uniforms I), Applies read k r o J w.1.1 w.2 := by
  have : IsProbabilityMeasure θ :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable).mp
      (hθ ▸ inferInstance)
  have h₁ : ∀ᵐ w ∂P.prod (uniforms I), Applies read k r o J (f w.1) w.2 := by
    filter_upwards [(hf.2 o J hc).2] with w hw
    obtain ⟨_,hy,_,_,hd,ha,_,_⟩ := hw
    exact ⟨simple_regular hy,fun i => ⟨(hd i).1,fun hi z hz => (ha i hi 0 z hz).1 rfl⟩⟩
  have hm := applies_meas hf.1 o J
  have h₂ := hp.prod (MeasurePreserving.id (uniforms I))
  have h₃ : ∀ᵐ w ∂μ.prod (uniforms I), Applies read k r o J w.1 w.2 := by
    rw [← h₂.map_eq]
    exact (ae_map_iff h₂.measurable.aemeasurable hm).mpr h₁
  have h₄ : (θ.prod (uniforms I)).map (Prod.map Subtype.val id) = μ.prod (uniforms I) := by
    rw [← Measure.map_prod_map _ _ measurable_subtypeVal measurable_id,hθ,Measure.map_id]
  rw [← h₄] at h₃
  exact ae_of_ae_map (measurable_subtypeVal.prodMap measurable_id).aemeasurable h₃

theorem act_at_density (hf : FiniteChanges.{v} P f μ read k r) (hp : MeasurePreserving f P μ)
    (hθ : θ.map Subtype.val = μ) (hc : Compatible r o J) :
    (θ.prod (uniforms I)).map (fun w => act read k r o w.1 (w.2,J)) ≤
      (∏ i ∈ J, mass μ read (r i))⁻¹ • θ := by
  have hm := act_at_meas hf.1 o J
  obtain ⟨_,_,hE,hl,_⟩ := (hf.2 o J hc).1
  have h₁ : Measurable (fun w : AxisZ × Seeds I => changed read k r o J w) :=
    (hf.1.2.2.1 J).2.comp (measurable_prodMk_left (x := o))
  have h₄ : (θ.prod (uniforms I)).map (Prod.map Subtype.val id) = μ.prod (uniforms I) := by
    rw [← Measure.map_prod_map _ _ measurable_subtypeVal measurable_id,hθ,Measure.map_id]
  refine Measure.le_iff.mpr fun A hA => ?_
  obtain ⟨B,hB,rfl⟩ := hA
  rw [Measure.map_apply hm (measurable_subtypeVal hB)]
  have he : (fun w : Clock × Seeds I => act read k r o w.1 (w.2,J)) ⁻¹' (Subtype.val ⁻¹' B) =ᵐ[
      θ.prod (uniforms I)] Prod.map Subtype.val id ⁻¹' (changed read k r o J ⁻¹' B) := by
    refine eventuallyEqSet_iff.mpr ?_
    filter_upwards [applies_ae hf hp hθ hc] with w hw
    change (act read k r o w.1 (w.2,J)).1 ∈ B ↔ changed read k r o J (w.1.1,w.2) ∈ B
    rw [hw.act]
  rw [measure_congr he,← Measure.map_apply (measurable_subtypeVal.prodMap measurable_id) (h₁ hB),
    h₄,← Measure.map_apply h₁ hB,hl,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,
    ← Measure.map_apply measurable_subtypeVal hB,hθ,ProbabilityTheory.cond,hE,
    FunLike.coe_smul,Pi.smul_apply,smul_eq_mul]
  exact mul_le_mul_right (Measure.restrict_apply_le _ _) _

/-- The law of the collection is on a list of compatible collections, whose changes have
density at most K. -/
theorem act_density {K : ℝ≥0∞} {L : Set (Finset I)} {l : Measure (Finset I)}
    [IsProbabilityMeasure l] (hf : FiniteChanges.{v} P f μ read k r)
    (hp : MeasurePreserving f P μ) (hθ : θ.map Subtype.val = μ) (hl : ∀ᵐ J ∂l, J ∈ L)
    (hc : ∀ J ∈ L, Compatible r o J ∧ (∏ i ∈ J, mass μ read (r i))⁻¹ ≤ K)
    (hQ : ∀ i t y, Inside (r i).band (o i) t y → t ∈ Ioo Q.lo Q.hi ∧ y ∈ Q.sites) :
    (θ.prod ((uniforms I).prod l)).map (uncurry (act read k r o)) ≤ K • θ ∧
      ∀ᵐ w ∂θ.prod ((uniforms I).prod l),
        Adds (points Q read k r o w.1 w.2) w.1 (act read k r o w.1 w.2) := by
  have : IsProbabilityMeasure θ :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable).mp
      (hθ ▸ inferInstance)
  let U := uniforms I
  have : IsProbabilityMeasure U := seeds_prob
  -- the law of the collection first
  have hs : MeasurePreserving (fun w : Finset I × Clock × Seeds I => (w.2.1,w.2.2,w.1))
      (l.prod (θ.prod U)) (θ.prod (U.prod l)) :=
    (measurePreserving_prodAssoc θ U l).comp Measure.measurePreserving_swap
  have hm := act_meas hf.1 o
  constructor
  · refine Measure.le_iff.mpr fun A hA => ?_
    rw [Measure.map_apply hm hA,← hs.map_eq,Measure.map_apply hs.measurable (hm hA),
      Measure.prod_apply (hs.measurable (hm hA)),FunLike.coe_smul,Pi.smul_apply,smul_eq_mul]
    calc _ ≤ ∫⁻ _, K*θ A ∂l := by
          refine lintegral_mono_ae ?_
          filter_upwards [hl] with J hJ
          obtain ⟨hc,hK⟩ := hc J hJ
          have h := (act_at_density hf hp hθ hc).trans
            (show _ ≤ K • θ from by gcongr) A
          rw [Measure.map_apply (act_at_meas hf.1 o J) hA] at h
          exact h
      _ = K*θ A := by rw [lintegral_const,measure_univ,mul_one]
  · have h₁ : MeasurableSet {w : Clock × Seeds I × Finset I |
        Applies read k r o w.2.2 w.1.1 w.2.1} := by
      have h : MeasurableSet {w : (AxisZ × Seeds I) × Finset I |
          Applies read k r o w.2 w.1.1 w.1.2} :=
        measurableSet_setOfPred.mpr (measurable_from_prod_countable_left fun J =>
          measurableSet_setOfPred.mp (applies_meas hf.1 o J))
      have hg : Measurable (fun w : Clock × Seeds I × Finset I => ((w.1.1,w.2.1),w.2.2)) :=
        ((measurable_subtypeVal.comp measurable_fst).prodMk measurable_snd.fst).prodMk
          measurable_snd.snd
      exact hg h
    have h₂ : ∀ᵐ w ∂l.prod (θ.prod U), Applies read k r o w.1 w.2.1.1 w.2.2 := by
      refine (Measure.ae_prod_iff_ae_ae (hs.measurable h₁)).mpr ?_
      filter_upwards [hl] with J hJ using applies_ae hf hp hθ (hc J hJ).1
    have h₃ : ∀ᵐ w ∂θ.prod (U.prod l), Applies read k r o w.2.2 w.1.1 w.2.1 := by
      rw [← hs.map_eq]
      exact (ae_map_iff hs.measurable.aemeasurable h₁).mpr h₂
    filter_upwards [h₃] with w hw using hw.act_adds hQ

end Law

end TetrominoDeposition.Shells.Lines
