/- Le Chen. X1b. Insertion at unit rate. Adapted from Bar/Meeting.lean. -/
module

public import TetrominoDeposition.Sh.VacancyLaws.Tests
public import TetrominoDeposition.Mix.PathCount
public import TetrominoDeposition.Cell.ScoreFieldLaw
public import TetrominoDeposition.Exchange.PriceIdentity.MeckeJump
public import TetrominoDeposition.Exchange.PriceIdentity.MeetByFromWin

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

open MeasureTheory Exchange Exchange.PriceIdentity Cell
open scoped ENNReal
namespace Count
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T : Time} {A B : Sources}

open Ages.Insert (addRing)

variable {n : Counts} {a : ℤ} {hor : Time}

lemma counts_insertAt (hn : regular n) (a : ℤ) (u : Time) :
    Exchange.PriceIdentity.countsOf (insertAt (a, true) u (fieldOf n allSticky)) =
      addRing a u n := by
  funext i t
  have h := congrFun (congrFun (Exchange.PriceIdentity.countsOf_fieldOf hn allSticky) i) t
  unfold Exchange.PriceIdentity.countsOf at h ⊢
  unfold insertAt addRing
  rw [← h]
  simp only [Prod.mk.injEq, and_true, reduceCtorEq, and_false, false_and, ite_false, add_zero,
    eq_comm (a := a)]
  exact add_right_comm _ _ _

/-- The points of the sticky stream are the rings of the site by the horizon, each once. -/
lemma sum_rings (hn : regular n) (f : Time → ℝ≥0∞) :
    ∑ k ∈ Finset.range (fieldOf n allSticky (a, true) hor),
        f (point (fieldOf n allSticky) (a, true) hor k) =
      ∑' v : {v : Time // v ≤ hor ∧ ring n a v}, f v := by
  let e : Fin (fieldOf n allSticky (a, true) hor) → {v : Time // v ≤ hor ∧ ring n a v} :=
    fun k => ⟨point (fieldOf n allSticky) (a, true) hor k,
      Exchange.PriceIdentity.Telescope.point_le a true k,
      (Exchange.PriceIdentity.Telescope.point_ring hn k.2).1.1⟩
  have he : Function.Bijective e := by
    constructor
    · intro k k' h
      have h1 := (Exchange.PriceIdentity.Telescope.point_ring hn k.2).2
      have h2 := (Exchange.PriceIdentity.Telescope.point_ring hn k'.2).2
      rw [show point (fieldOf n allSticky) (a, true) hor k =
        point (fieldOf n allSticky) (a, true) hor k' from congrArg Subtype.val h, h2] at h1
      exact Fin.ext h1.symm
    · rintro ⟨v, hv, hr⟩
      obtain ⟨m, k, hk, h⟩ :=
        Exchange.PriceIdentity.Telescope.ring_point (b := allSticky) hn hr hv
      obtain rfl : true = m := (Exchange.PriceIdentity.Telescope.point_ring hn hk).1.2
      exact ⟨⟨k, hk⟩, Subtype.ext h⟩
  rw [← (Equiv.ofBijective e he).tsum_eq, tsum_fintype, Finset.sum_range]
  rfl

lemma insert (hN : Clocks P N) (a : ℤ) (hor : Time)
    (F : Counts × Time → ℝ≥0∞) (hF : Measurable F) :
    let S := fun ω => ∑' v : {v : Time // v ≤ hor ∧ ring (N ω) a v}, F (N ω, v)
    AEMeasurable S P ∧
      ∫⁻ ω, S ω ∂P =
        ∫⁻ t in Ioo (0 : ℝ) (hor : ℝ), ∫⁻ ω, F (addRing a t.toNNReal (N ω), t.toNNReal) ∂P := by
  have hMC := Mix.all_marked hN
  let F' : ClockField × Time → ℝ≥0∞ := fun x => F (Exchange.PriceIdentity.countsOf x.1, x.2)
  have hF' : Measurable F' := hF.comp
    ((Exchange.PriceIdentity.countsOf_meas.comp measurable_fst).prodMk measurable_snd)
  have hreg : ∀ᵐ ω ∂P, regular (N ω) := (search_event hN).mono fun _ h => h.1.1
  have hS : (fun ω => ∑' v : {v : Time // v ≤ hor ∧ ring (N ω) a v}, F (N ω, v)) =ᵐ[P]
      lSum N (fun _ => allSticky) hor F' a true := by
    filter_upwards [hreg] with ω hω
    rw [← sum_rings hω fun v => F (N ω, v)]
    unfold lSum
    simp only [F', Exchange.PriceIdentity.countsOf_fieldOf hω]
  refine ⟨(Exchange.PriceIdentity.lSum_aemeasurable hMC hor hF' a true).congr hS.symm, ?_⟩
  rw [lintegral_congr_ae hS, Exchange.PriceIdentity.mecke_F_per hMC hor hF' a true]
  have h1 : (intensity 1 true : ℝ≥0∞) = 1 := by simp [intensity, fraction]; rfl
  rw [h1, one_mul]
  unfold rInt
  refine lintegral_congr fun t => lintegral_congr_ae ?_
  filter_upwards [hreg] with ω hω
  simp only [F', counts_insertAt hω]

end Count

end TetrominoDeposition.Sh.Vacancy
