/- Le Chen. X1b. Actual jumps and the signed mean change in backward age. -/
module

public import TetrominoDeposition.Sh.VacancyLaws.Signed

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

def controlled (P : Measure Ω) (N : Ω → Counts) (T : Time) (A B : Sources) (M : Ω → ℝ) :=
  Integrable M P ∧ ∀ᵐ ω ∂P, 0 ≤ M ω ∧ ∀ s ∈ Icc 0 (T:ℝ), ∀ b : ℝ,
    absoluteCost (atAge (N ω) T A B s) b ≤ M ω * (1 + |b|)

variable {M : Ω → ℝ}

lemma base_le (D : Rows) (b : ℝ) : |base D b| ≤ absoluteCost D b :=
  (le_add_of_nonneg_right (tsum_nonneg fun i => abs_nonneg (last D b i - base D b))).trans
    (le_add_of_nonneg_right (tsum_nonneg fun i => abs_nonneg (first D b i - base D b)))

lemma base_int (hN : Clocks P N) (hj : Joint T A B) (hm : controlled P N T A B M)
    {s : ℝ} (hs : s ∈ Icc 0 (T:ℝ)) (b : ℝ) :
    Integrable (fun ω => base (atAge (N ω) T A B s) b) P := by
  obtain ⟨f,hf,he⟩ := hj.2.1
  apply (hm.1.mul_const (1+|b|)).mono'
  · apply AEMeasurable.aestronglyMeasurable
    refine (hf.comp (hN.1.prodMk (measurable_const (a := (s,b))))).aemeasurable.congr ?_
    exact (Cell.search_event hN).mono fun ω h => he _ h.1 _ hs _
  filter_upwards [hm.2] with ω h
  rw [Real.norm_eq_abs]
  exact (base_le _ _).trans (h.2 s hs b)

lemma age_mem (ha : 0 ≤ a) (hd : d ≤ (T:ℝ)) :
    ∀ᵐ s ∂volume.restrict (Ioo a d), s ∈ Icc 0 (T:ℝ) :=
  (ae_restrict_mem measurableSet_Ioo).mono fun _ h => ⟨ha.trans h.1.le,h.2.le.trans hd⟩

lemma balance (hv : AnchorVacancy) (ht : 0 < T) (hs : Separated A B) {n : Counts} (hn : good n)
    (s : ℝ) : Regular (atAge n T A B s) ∧ Balance (atAge n T A B s) :=
  ((hv.2 n hn T ht A B hs).1 _ (Observe.face_span T s).1 (Observe.face_span T s).2).2.2

lemma finite_mass (hN : Clocks P N) (hv : AnchorVacancy) (ht : 0 < T) (hs : Separated A B)
    (hm : controlled P N T A B M) (ha : 0 ≤ a) (hd : d ≤ (T:ℝ))
    (b σ : ℝ) (he : |σ| = 1) :
    (∫⁻ x, proposed (atAge (N x.2) T A B x.1) b σ ∂ages P a d) ≠ ⊤ := by
  have h := (hm.1.mul_const (1+|b|)).comp_snd (volume.restrict (Ioo a d))
  have hfin := (lintegral_ofReal_ne_top_iff_integrable h.abs.1
    (Filter.Eventually.of_forall (fun _ => abs_nonneg _))).mpr h.abs
  refine ne_of_lt (lt_of_le_of_lt (lintegral_mono_ae ?_) (lt_top_iff_ne_top.mpr hfin))
  unfold ages
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Cell.search_event hN),
    Measure.quasiMeasurePreserving_snd.ae hm.2,
    Measure.quasiMeasurePreserving_fst.ae (age_mem ha hd)] with x hn hM hx
  exact ((on_sites (balance hv ht hs hn.1 x.1).2 b).2.1 σ he).trans
    (ENNReal.ofReal_le_ofReal ((hM.2 x.1 hx b).trans (le_abs_self _)))

lemma signed_mean {E : Type*} [MeasurableSpace E] {μ : Measure E} {g : E → ℝ}
    (F : ℝ → E → ℝ≥0∞) (h : ∀ σ : ℝ, |σ| = 1 →
      AEMeasurable (F σ) μ ∧ (∫⁻ x, F σ x ∂μ) ≠ ⊤)
    (he : ∀ᵐ x ∂μ, (F 1 x).toReal - (F (-1) x).toReal = g x) :
    Integrable g μ ∧ (∫ x, g x ∂μ) =
      (∫⁻ x, F 1 x ∂μ).toReal - (∫⁻ x, F (-1) x ∂μ).toReal := by
  obtain ⟨hp,fp⟩ := h 1 abs_one
  obtain ⟨hn,fn'⟩ := h (-1) (by simp)
  have ip := integrable_toReal_of_lintegral_ne_top hp fp
  have im := integrable_toReal_of_lintegral_ne_top hn fn'
  refine ⟨(ip.sub im).congr he,?_⟩
  rw [← integral_congr_ae (show (fun x => (F 1 x).toReal - (F (-1) x).toReal) =ᵐ[μ] g from he),
    integral_sub ip im,integral_toReal hp (ae_lt_top' hp fp),integral_toReal hn (ae_lt_top' hn fn')]

end Change

open Vacancy.Change MeasureTheory
universe u

theorem meanChange : MeanChange.{u} := by
  intro hv hq htelescope hdom Ω _ P _ N hN T ht A B hs hj a d ha had hd b
  obtain ⟨M,hm⟩ := hdom hv hq Ω P N hN T ht A B hs
  obtain ⟨f,hf,he⟩ := Observe.readPiece T A B a d b
  have tr := fun σ => transfer hN hv hj ha hd b σ hf he
  have fin := fun σ => finite_mass hN hv ht hs (M := M) hm ha hd b σ
  let L := fun σ ω => actual f T (N ω) σ
  let R := fun σ (x : ℝ × Ω) => proposed (atAge (N x.2) T A B x.1) b σ
  have hr := signed_mean (μ := ages P a d) (g := fun x =>
    generator (atAge (N x.2) T A B x.1) b) R (fun σ h => ⟨(tr σ).2.1,fin σ h⟩)
    (by
      unfold ages
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Cell.search_event hN)] with x h
      exact (on_sites (balance hv ht hs h.1 x.1).2 b).1)
  have hl := signed_mean (μ := P) (g := fun ω =>
    base (atAge (N ω) T A B a) b - base (atAge (N ω) T A B d) b)
    L (fun σ h => ⟨(tr σ).1,(tr σ).2.2.trans_ne (fin σ h)⟩) (by
      have quiet (s : ℝ) : ∀ᵐ ω ∂P, ∀ j, ¬ring (N ω) j (T-s.toNNReal) :=
        ae_all_iff.mpr fun j => Cell.quiet_at hN j _
      filter_upwards [Cell.search_event hN,quiet a,quiet d] with ω hg qa qd
      obtain ⟨hc,ec⟩ := htelescope hv _ hg.1 T ht A B hs a d ha had hd qa qd b
      have hfin : {p : ℤ × Time | p.2 ≤ T ∧ ring (N ω) p.1 p.2 ∧ f (N ω,p.2) ≠ 0}.Finite :=
        hc.subset fun p hp => ⟨hp.1,hp.2.1,by rw [← he _ hg.1 _ hp.1]; exact hp.2.2⟩
      exact (on_rings hg.1 T f hfin).trans ((tsum_congr fun _ => tsum_congr
        fun t => he _ hg.1 _ t.2.1).trans ec.symm))
  have ia := base_int hN hj (M := M) hm (s := a) ⟨ha,had.trans hd⟩ b
  have id' := base_int hN hj (M := M) hm (s := d) ⟨ha.trans had,hd⟩ b
  have ih := hr.1
  unfold ages at ih hr
  unfold meanBase integralOn
  rw [← integral_sub ia id',← integral_prod _ ih,hl.2,hr.2]
  exact congrArg₂ (· - ·) (congrArg ENNReal.toReal (tr 1).2.2)
    (congrArg ENNReal.toReal (tr (-1)).2.2)

end TetrominoDeposition.Sh.Vacancy
