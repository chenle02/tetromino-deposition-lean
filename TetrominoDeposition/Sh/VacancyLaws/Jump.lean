/- Le Chen. X1b. A measurable reader at the two faces of an actual ring. -/
module

public import TetrominoDeposition.Sh.VacancyLaws.Trial
public import TetrominoDeposition.Sh.VacancyLaws.Area
public import TetrominoDeposition.Sh.VacancyLaws.AgeTarget
public import TetrominoDeposition.Sh.Vacancy.History

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

open CuttingPlanarity MeasureTheory Exchange.PriceIdentity
namespace Observe

abbrev Stamp := Counts × Time

def valid (T : Time) : Set Stamp := {z | good z.1 ∧ z.2 ≤ T}

def timedScan (T : Time) (A B : Sources) (e : Bool) :
    Scan (valid T) (fun z => rows z.1 T A B (layer (z.2,e))) := by
  let P : Stamp → Probe.Input := fun z => (z.1,(T,false),(z.2,e),(z.2,e))
  let Q : Stamp → Probe.Input := fun z => (z.1,(z.2,e),(0,true),(0,true))
  have m : Measurable (fun z : Stamp => (z.2,e)) := measurable_snd.prodMk measurable_const
  have hp : Measurable P := measurable_fst.prodMk (measurable_const.prodMk (m.prodMk m))
  have hq : Measurable Q := measurable_fst.prodMk (m.prodMk measurable_const)
  have hs (z : Stamp) : Span (Probe.lo (Q z)) (Probe.hi (Q z)) := by
    change Span (layer (z.2,e)) (post 0)
    cases e
    · exact ⟨pre_layer _ _,post_layer _ _,(pre_le_post _).trans (post_zero _),le_rfl⟩
    exact ⟨post_layer _ _,post_layer _ _,post_zero _,le_rfl⟩
  exact ⟨fun i => readArrival (G := valid T) hp (fun _ h => h.1) A i,
    fun i => readArrival (G := valid T) hp (fun _ h => h.1) B i,
    fun i => readCont (G := valid T) hq (fun _ h => h.1) (fun z _ => hs z) i,
    fun _ h => arrival_finite h.1 _ _ _,fun _ h => arrival_finite h.1 _ _ _⟩

lemma readPiece (T : Time) (A B : Sources) (a d b : ℝ) :
    ∃ f : Stamp → ℝ, Measurable f ∧
      ∀ n, good n → ∀ t ≤ T, f (n,t) = piece n T A B a d b t := by
  let w := fun e => (timedScan T A B e).baseW (measurable_const (a := b))
  let S : Set Stamp := {z | (z.2:ℝ) ∈ Ioo ((T:ℝ)-d) ((T:ℝ)-a)}
  have hm : MeasurableSet S :=
    (show Measurable (fun z : Stamp => (z.2:ℝ)) from NNReal.continuous_coe.measurable.comp measurable_snd) measurableSet_Ioo
  refine ⟨S.indicator (fun z => (w false).valR z - (w true).valR z),
    ((w false).val_meas.sub (w true).val_meas).indicator hm,?_⟩
  intro n hn t ht
  have hz : (n,t) ∈ valid T := ⟨hn,ht⟩
  rw [indicator,← (w false).val_eq _ hz,← (w true).val_eq _ hz]
  simp [S,piece,dropAt,base,layer]

end Observe
open MeasureTheory Exchange Exchange.PriceIdentity
open scoped ENNReal NNReal
namespace Change
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T : Time} {A B : Sources} {a d : ℝ}

def step (D : Rows) (b : ℝ) (j : ℤ) := last D b j - first D b j

lemma fresh {s : ℝ} (hs : s ∈ Ioo 0 (T:ℝ)) {n : Counts} (hn : good n)
    (hq : ∀ i, ¬ring n i (T-s.toNNReal)) (hv : AnchorVacancy) (j : ℤ) (a d b : ℝ) :
    let t := ((T:ℝ)-s).toNNReal
    piece (Ages.Insert.addRing j t n) T A B a d b t =
      if s ∈ Ioo a d then step (atAge n T A B s) b j else 0 := by
  have lt : s.toNNReal < T := by
    rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ hs.1.le]
    exact hs.2
  have eq : ((T:ℝ)-s).toNNReal = T-s.toNNReal := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hs.2.le),NNReal.coe_sub lt.le,
      Real.coe_toNNReal _ hs.1.le]
  have hg := PriceTable.InsertChain.good_addRing (z := j) hn (tsub_pos_of_lt lt) hq
  obtain ⟨e,ep,ef⟩ := hv.1 _ _ hn hg T _ tsub_le_self j hq
    (fun _ _ => Ages.Insert.ring_add hn.1 (tsub_pos_of_lt lt) hq) A B
  have he : (T:ℝ)-s ∈ Ioo ((T:ℝ)-d) ((T:ℝ)-a) ↔ s ∈ Ioo a d := by
    simp only [mem_Ioo,sub_lt_sub_iff_left,and_comm]
  dsimp only [piece,dropAt,atAge]
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr hs.2.le)]
  simp only [he]
  rw [eq,ep,ef,
    face,ite_eq_right (Real.toNNReal_pos.mpr hs.1).ne',e]
  rfl

def actual (f : Observe.Stamp → ℝ) (T : Time) (n : Counts) (σ : ℝ) :=
  ∑' j : ℤ, ∑' t : {t : Time // t ≤ T ∧ ring n j t}, ENNReal.ofReal (σ*f (n,t))

def proposed (D : Rows) (b σ : ℝ) :=
  ∑' j, ENNReal.ofReal (σ * step D b j)

def ages (P : Measure Ω) (a d : ℝ) := (volume.restrict (Ioo a d)).prod P

lemma version_ae (hN : Clocks P N) (ha : 0 ≤ a) (hd : d ≤ (T:ℝ)) (b : ℝ)
    {F : Counts → ℝ → ℝ → ℝ} (hv : Version T F) :
    AEMeasurable (fun x : ℝ × Ω => F (N x.2) x.1 b) (ages P a d) := by
  obtain ⟨f,hf,he⟩ := hv
  unfold ages
  refine (hf.comp ((hN.1.comp measurable_snd).prodMk
    (measurable_fst.prodMk (measurable_const (a := b))))).aemeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (measurableSet_Ioo (a := a) (b := d))),
    Measure.quasiMeasurePreserving_snd.ae (Cell.search_event hN)] with x hs hn
  exact he _ hn.1 _ ⟨ha.trans hs.1.le,hs.2.le.trans hd⟩ b

lemma transfer (hN : Clocks P N) (hv : AnchorVacancy) (hj : Joint T A B)
    (ha : 0 ≤ a) (hd : d ≤ (T:ℝ)) (b σ : ℝ)
    {f : Observe.Stamp → ℝ} (hf : Measurable f)
    (he : ∀ n, good n → ∀ t ≤ T, f (n,t) = piece n T A B a d b t) :
    AEMeasurable (fun ω => actual f T (N ω) σ) P ∧
    AEMeasurable (fun x : ℝ × Ω => proposed (atAge (N x.2) T A B x.1) b σ) (ages P a d) ∧
    (∫⁻ ω, actual f T (N ω) σ ∂P) =
      ∫⁻ x, proposed (atAge (N x.2) T A B x.1) b σ ∂ages P a d := by
  let F := fun z => ENNReal.ofReal (σ * f z)
  have hF : Measurable F := (measurable_const.mul hf).ennreal_ofReal
  let L := fun j (ω : Ω) => ∑' t : {t : Time // t ≤ T ∧ ring (N ω) j t}, F (N ω,t)
  let R := fun j (x : ℝ × Ω) => ENNReal.ofReal (σ * step (atAge (N x.2) T A B x.1) b j)
  have hl (j) : AEMeasurable (L j) P := (Count.insert hN j T F hF).1
  have hr (j) : AEMeasurable (R j) (ages P a d) := by
    have w := (hj.1 j).2.2.2.2
    exact (aemeasurable_const.mul
      (version_ae hN ha hd b (Observe.subVersion w.2.1 w.1))).ennreal_ofReal
  refine ⟨AEMeasurable.tsum hl,AEMeasurable.tsum hr,?_⟩
  rw [show (fun ω => actual f T (N ω) σ) = (fun ω => ∑' j, L j ω) from rfl,
    show (fun x : ℝ × Ω => proposed (atAge (N x.2) T A B x.1) b σ) =
      (fun x => ∑' j, R j x) from rfl,lintegral_tsum hl,lintegral_tsum hr]
  apply tsum_congr
  intro j
  let G := fun t : ℝ => ∫⁻ ω, F (Ages.Insert.addRing j t.toNNReal (N ω),t.toNNReal) ∂P
  have hg : Measurable G := by
    have ht : Measurable (fun x : ℝ × Ω => x.1.toNNReal) :=
      continuous_real_toNNReal.measurable.comp measurable_fst
    exact Measurable.lintegral_prod_right (hF.comp (((Observe.addRing_meas j).comp
      (ht.prodMk (hN.1.comp measurable_snd))).prodMk ht))
  refine (Count.insert hN j T F hF).2.trans ((lintegral_Ioo_reflect T hg).symm.trans ?_)
  have hsub : Ioo a d ⊆ Ioo 0 (T:ℝ) := Ioo_subset_Ioo ha hd
  have hm : AEMeasurable (R j) ((volume.restrict (Ioo a d)).prod P) := hr j
  unfold ages
  rw [lintegral_prod _ hm,← Measure.restrict_restrict_of_subset hsub,← lintegral_indicator (measurableSet_Ioo (a := a) (b := d))]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hq : ∀ᵐ ω ∂P, ∀ i, ¬ring (N ω) i (T-s.toNNReal) :=
    ae_all_iff.mpr fun i => Cell.quiet_at hN i _
  have lt : ((T:ℝ)-s).toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr (by linarith [hs.1])
  have eq : ((T:ℝ)-s).toNNReal = T-s.toNNReal := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hs.2.le),NNReal.coe_sub
      (Real.toNNReal_le_iff_le_coe.mpr hs.2.le),Real.coe_toNNReal _ hs.1.le]
  have hp : 0 < T-s.toNNReal := by
    rw [← eq]
    exact Real.toNNReal_pos.mpr (sub_pos.mpr hs.2)
  have calcG : G ((T:ℝ)-s) = ∫⁻ ω, ENNReal.ofReal (σ *
      (if s ∈ Ioo a d then step (atAge (N ω) T A B s) b j else 0)) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [Cell.search_event hN,hq] with ω hn hquiet
    have ha' := PriceTable.InsertChain.good_addRing (z := j) hn.1 hp hquiet
    rw [← eq] at ha'
    unfold F
    rw [he _ ha' _ lt,fresh hs hn.1 hquiet hv j a d b]
  rw [calcG]
  by_cases hs' : s ∈ Ioo a d
  · simp only [indicator_of_mem hs',hs',ite_true]; rfl
  simp [hs']

end Change

end TetrominoDeposition.Sh.Vacancy
