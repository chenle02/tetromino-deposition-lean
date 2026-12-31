/-
Le Chen. Proofs of the two statements of Bar/MeetingTarget.lean.
`RingInsertion`: the insertion formula of Cell/InsertClosure.lean, applied to clocks whose marks
are all sticky. The sticky stream is then the clock itself, its points are the rings, each once,
and one added point is one added ring. No route enters, so nothing depends on the contact.
`MeetTest`: the two winners at a moving time are read from the clocks and the time together
(Bar/MovingTime.lean), and "just before" is tested at rational times.
-/
module

public import TetrominoDeposition.Bar.MeetingTarget
public import TetrominoDeposition.Bar.MovingTime
public import TetrominoDeposition.Exchange.PriceIdentity.MeckeJump

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Bar

open Graphical Cell
open Ages.Insert (addRing)
open Exchange.PriceIdentity (RelMeas relMeas_of_set relMeas_ex relMeas_all relMeas_const lSum rInt)

universe u

section Insertion

variable {n : Counts} {a : ℤ} {hor : Time}

lemma addRing_meas (a : ℤ) : Measurable fun p : Time × Counts => addRing a p.1 p.2 := by
  refine .of_eval fun i => .of_eval fun t => ?_
  have h : Measurable fun p : Time × Counts => p.2 i t := by fun_prop
  refine h.add (Measurable.ite ?_ measurable_const measurable_const)
  exact (MeasurableSet.const (i = a)).inter (measurableSet_le measurable_fst measurable_const)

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

theorem ringInsertion : RingInsertion.{u} := by
  intro Ω _ P _ N hN a hor
  refine ⟨addRing_meas a, fun F hF => ?_⟩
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

end Insertion

theorem meetTest : MeetTest := by
  intro hor l z
  let G : Set (Counts × Time) := {p | good p.1}
  have hg : ∀ p ∈ G, good p.1 := fun _ h => h
  have hM : Measurable fun _ : Counts × Time => edgeMarks := measurable_const
  have w (R : Counts × Time → Time) (hR : Measurable R) (z : ℤ) :=
    reads_winners (G := G) measurable_fst hM hR hg hor l z
  have hq (q : ℚ) : RelMeas G fun p : Counts × Time =>
      posA p.1 edgeMarks hor l (Real.toNNReal q) = posJ p.1 edgeMarks hor l (Real.toNNReal q) := by
    refine (relMeas_ex fun i : ℤ => (w (fun _ => Real.toNNReal q) measurable_const i).1.and
      (w (fun _ => Real.toNNReal q) measurable_const i).2).congr fun p _ => ?_
    exact ⟨fun ⟨i, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨_, h, rfl⟩⟩
  have hc : Measurable fun p : Counts × Time => (p.2 : ℝ) :=
    measurable_coe_nnreal_real.comp measurable_snd
  have h : RelMeas G fun p : Counts × Time => WinMeetPair p.1 edgeMarks hor l z p.2 p.2 :=
    (w _ measurable_snd z).1.and ((w _ measurable_snd (z+1)).2.and (relMeas_ex fun e : ℚ =>
      (relMeas_const _).and (relMeas_all fun q : ℚ =>
        (relMeas_of_set G (measurableSet_lt (hc.sub measurable_const) measurable_const)).imp
          ((relMeas_const _).imp ((relMeas_of_set G
            (measurableSet_lt measurable_const hc)).imp (hq q))))))
  obtain ⟨E, hE, h⟩ := h
  exact ⟨E, hE, fun n hn r _ _ => (h (n, r) hn).symm⟩

end TetrominoDeposition.Bar
