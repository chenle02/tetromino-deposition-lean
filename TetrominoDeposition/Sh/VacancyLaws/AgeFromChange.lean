/- Le Chen. X1b. Product integrability and exceptional prices at all age intervals. -/
module

public import TetrominoDeposition.Sh.VacancyLaws.MeanChange

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

open MeasureTheory Exchange Exchange.PriceIdentity
open scoped ENNReal NNReal
namespace Change
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T : Time} {A B : Sources} {a d : ℝ}

open MeasureTheory.Measure
variable {M : Ω → ℝ}

lemma prices (l r : ℝ) : Integrable (fun b : ℝ => 1 + |b|) (volume.restrict (Icc l r)) :=
  (continuous_const.add continuous_id.abs).integrableOn_Icc

lemma mean_int (hN : Clocks P N) (hj : Joint T A B) (hm : controlled P N T A B M)
    {s : ℝ} (hs : s ∈ Icc 0 (T:ℝ)) (l r : ℝ) :
    IntegrableOn (meanBase P N T A B s) (Icc l r) := by
  have hi := (prices l r).mul_prod hm.1
  suffices Integrable (fun z : ℝ × Ω => base (atAge (N z.2) T A B s) z.1)
      ((volume.restrict (Icc l r)).prod P) from this.integral_prod_left
  apply hi.mono'
  · obtain ⟨f,hf,he⟩ := hj.2.1
    apply AEMeasurable.aestronglyMeasurable
    refine (hf.comp ((hN.1.comp measurable_snd).prodMk
      ((measurable_const (a := s)).prodMk measurable_fst))).aemeasurable.congr ?_
    filter_upwards [quasiMeasurePreserving_snd.ae (Cell.search_event hN)] with z hn
    exact he _ hn.1 _ hs _
  filter_upwards [quasiMeasurePreserving_snd.ae hm.2] with z h
  rw [Real.norm_eq_abs]
  exact (base_le _ _).trans ((h.2 s hs z.1).trans_eq (mul_comm _ _))

def agrees (P : Measure Ω) (N : Ω → Counts) (T : Time) (A B : Sources)
    (F G : Rows → ℝ → ℝ) (ν : Measure ℝ) :=
  ∀ᵐ z ∂ν.prod (ages P 0 (T:ℝ)),
    F (atAge (N z.2.2) T A B z.2.1) z.1 = G (atAge (N z.2.2) T A B z.2.1) z.1

lemma same (hN : Clocks P N) (hv : AnchorVacancy) (ht : 0 < T) (hs : Separated A B)
    (hj : Joint T A B) (ν : Measure ℝ) [SigmaFinite ν] [NullSingletonClass ν] :
    agrees P N T A B generator gainSum ν := by
  have : SFinite (ages P 0 (T:ℝ)) := by unfold ages; infer_instance
  obtain ⟨g,mg,eg⟩ := hj.2.2.2.2.1
  obtain ⟨f,mf,ef⟩ := hj.2.2.2.2.2
  let Y := fun z : ℝ × ℝ × Ω => (N z.2.2,z.2.1,z.1)
  have my : Measurable Y := (hN.1.comp measurable_snd.snd).prodMk
    (measurable_snd.fst.prodMk measurable_fst)
  have me : MeasurableSet {z | g (Y z) = f (Y z)} :=
    measurableSet_eq_fun (mg.comp my) (mf.comp my)
  have valid : ∀ᵐ x ∂ages P 0 (T:ℝ), good (N x.2) ∧ x.1 ∈ Icc 0 (T:ℝ) := by
    unfold ages
    filter_upwards [quasiMeasurePreserving_snd.ae (Cell.search_event hN),
      quasiMeasurePreserving_fst.ae (age_mem (a := 0) (T := T) le_rfl le_rfl)] with x hn hx
    exact ⟨hn.1,hx⟩
  have equal : ∀ᵐ z ∂ν.prod (ages P 0 (T:ℝ)), g (Y z) = f (Y z) := by
    apply (ae_prod_iff_ae_ae me).mpr
    apply (ae_ae_comm (p := fun b x => g (Y (b,x)) = f (Y (b,x))) me).mpr
    filter_upwards [valid] with x hx
    obtain ⟨hr,hb⟩ := balance hv ht hs hx.1 x.1
    filter_upwards [hr.2.2.2.1.countable.ae_notMem ν] with b h
    exact (eg _ hx.1 _ hx.2 b).trans (((hb.2.1 b h).2).trans (ef _ hx.1 _ hx.2 b).symm)
  unfold agrees
  filter_upwards [equal,quasiMeasurePreserving_snd.ae valid] with z h hz
  exact (eg _ hz.1 _ hz.2 _).symm.trans (h.trans (ef _ hz.1 _ hz.2 _))

lemma local_int (hN : Clocks P N) (hv : AnchorVacancy) (ht : 0 < T) (hs : Separated A B)
    (hm : controlled P N T A B M) (F : Rows → ℝ → ℝ)
    (hw : Version T (fun n s => F (atAge n T A B s)))
    (hb : ∀ D, Balance D → ∀ b, |F D b| ≤ absoluteCost D b) :
    LocalIntegral P N T A B F := by
  let ν := volume.restrict (Ioo 0 (T:ℝ))
  have hi := hm.1.comp_snd ν
  have he : ∀ᵐ z ∂ν.prod P, good (N z.2) ∧ z.1 ∈ Icc 0 (T:ℝ) ∧
      ∀ b, |F (atAge (N z.2) T A B z.1) b| ≤ M z.2 * (1 + |b|) := by
    filter_upwards [quasiMeasurePreserving_snd.ae (Cell.search_event hN),
      quasiMeasurePreserving_snd.ae hm.2,
      quasiMeasurePreserving_fst.ae (age_mem (a := 0) (T := T) le_rfl le_rfl)] with z hn h hz
    exact ⟨hn.1,hz,fun b => (hb _ (balance hv ht hs hn.1 z.1).2 b).trans (h.2 _ hz b)⟩
  constructor
  · refine Filter.Eventually.of_forall fun b =>
      (hi.mul_const (1+|b|)).mono' (version_ae hN le_rfl le_rfl b hw).aestronglyMeasurable ?_
    filter_upwards [he] with z h
    rw [Real.norm_eq_abs]
    exact h.2.2 b
  intro l r
  apply ((prices l r).mul_prod hi).mono'
  · obtain ⟨f,mf,ef⟩ := hw
    apply AEMeasurable.aestronglyMeasurable
    refine (mf.comp ((hN.1.comp measurable_snd.snd).prodMk
      (measurable_snd.fst.prodMk measurable_fst))).aemeasurable.congr ?_
    filter_upwards [quasiMeasurePreserving_snd.ae he] with z h
    exact ef _ h.1 _ h.2.1 _
  filter_upwards [quasiMeasurePreserving_snd.ae he] with z h
  rw [Real.norm_eq_abs]
  exact (h.2.2 z.1).trans_eq (mul_comm _ _)

end Change

open Vacancy.Change MeasureTheory MeasureTheory.Measure
universe u

theorem ageFromChange : AgeFromChange.{u} := by
  intro hv hq tel dom ch Ω _ P _ N hN T ht A B hs hj
  obtain ⟨M,hm⟩ := dom hv hq Ω P N hN T ht A B hs
  have get := local_int hN hv ht hs (M := M) hm
  have bound (D : Rows) (h : Balance D) (b : ℝ) := (on_sites h b).2.2
  have ig : LocalIntegral P N T A B generator :=
    get _ hj.2.2.2.2.1 fun D h b =>
      (abs_sub (suffixSum D b) (prefixSum D b)).trans (bound D h b)
  have : SFinite (ages P 0 (T:ℝ)) := by unfold ages; infer_instance
  have equiv := ae_ae_of_ae_prod (same hN hv ht hs hj volume)
  have eq : ∀ᵐ b : ℝ, ∀ a d : ℝ, 0 ≤ a → a ≤ d → d ≤ (T:ℝ) →
      integralOn P N T A B generator a d b = integralOn P N T A B gainSum a d b := by
    filter_upwards [equiv] with b h
    intro a d ha _ hd
    have he := ae_ae_of_ae_prod h
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo ha hd) he] with s h'
    exact integral_congr_ae h'
  have idn := ch hv hq tel dom Ω P N hN T ht A B hs hj
  refine ⟨fun s h => ⟨base_int hN hj (M := M) hm h,mean_int hN hj (M := M) hm h⟩,
    get _ hj.2.2.1 (fun D h b => (le_add_of_nonneg_right (abs_nonneg _)).trans (bound D h b)),
    get _ hj.2.2.2.1 (fun D h b => (le_add_of_nonneg_left (abs_nonneg _)).trans (bound D h b)),
    ig,⟨?_,?_⟩,?_,?_⟩
  · filter_upwards [ig.1,equiv] with b h he
    exact h.congr he
  · intro l r
    exact (ig.2 l r).congr (same hN hv ht hs hj _)
  · filter_upwards [eq] with b h
    exact fun a d ha had hd => ⟨idn a d ha had hd b,h a d ha had hd⟩
  intro a d ha had hd l r
  exact ⟨integral_congr_ae (Filter.Eventually.of_forall (idn a d ha had hd)),
    integral_congr_ae (ae_restrict_of_ae (eq.mono fun _ h => h a d ha had hd))⟩

end TetrominoDeposition.Sh.Vacancy
