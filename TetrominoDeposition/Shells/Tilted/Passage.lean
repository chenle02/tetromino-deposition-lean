/-
Le Chen. The tilted score of the forward clocks is the greatest tilted reward of the
ordinary histories on (-t,0). For use in H07 and H08. Book, Chapter 16 and the definition of
F_t(h).
-/
module

public import TetrominoDeposition.Shells.TiltedTarget
public import TetrominoDeposition.Shells.Diameter.Panels
public import TetrominoDeposition.Shells.Diameter.BinsCanonical
public import TetrominoDeposition.Shells.PassageAgreement.Closure
public import TetrominoDeposition.Cell.FlatScore

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Tilted

open Graphical (Counts good Time)

universe u

/-- The histories on (-t,0) which start at the output zero. -/
def FromZero (t : ℝ) (X : Cell.AxisZ) (q : History) : Prop :=
  Diameter.panel (-t) t X q ∧ q.start = 0

/-- The first half of the axis is not read. -/
lemma score_greatest {n : Counts} (hn : good n) (b : Cell.Bits) (X : Cell.RecordZ)
    (t : Time) (h : ℝ) :
    IsGreatest ((fun q : History => h*q.displacement+q.reward) ''
        {q | FromZero t (X,Cell.storeField (Cell.fieldOf n b)) q})
      (Cell.lineScore n (Cell.marks b) 0 (Cell.initialWindow t) .output h) := by
  have hset := (passageAgreement n hn b X 0 t zero_le 0).1
  have hmax := Cell.profile_max (b := Cell.marks b) (s := 0) (t := t) (y := 0) hn
    (fun x : ℤ => h*(x:ℝ))
  have haff := Cell.affine_height hn (Cell.marks b) t 0 h
  rw [Int.cast_zero,mul_zero,sub_zero] at haff
  rw [← haff]
  have conv : ∀ p : History,
      Diameter.panel (-(t:ℝ)) t (X,Cell.storeField (Cell.fieldOf n b)) p ↔
        p.Across (X,Cell.storeField (Cell.fieldOf n b)) none
          (before (-(t:ℝ))) (before (-((0:Time):ℝ))) := fun p => by
    simp only [Diameter.panel,neg_add_cancel,NNReal.coe_zero,neg_zero]
  constructor
  · obtain ⟨w,hw,he⟩ := hmax.1
    rw [← hset] at hw
    obtain ⟨p,hp,hs,rfl⟩ := hw
    refine ⟨p,⟨(conv p).mpr hp,hs⟩,?_⟩
    rw [← he]
    simp only [Cell.offer,History.displacement,hs,sub_zero]
  · rintro _ ⟨p,⟨hp,hs⟩,rfl⟩
    have hw : (p.word,p.finish,p.reward) ∈ Graphical.routes n (Cell.marks b) 0 t 0 := by
      rw [← hset]
      exact ⟨p,(conv p).mp hp,hs,rfl⟩
    have := hmax.2 (mem_image_of_mem _ hw)
    simpa only [Cell.offer,History.displacement,hs,sub_zero] using this

/-- F_t(h) is the greatest value of h d - C(π), for all durations and tilts at once. -/
theorem excess_greatest {α : unitInterval} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} {M : Ω → Cell.Bits} (hm : MarkedClocks α P N M)
    (v : ℝ → ℝ) :
    ∀ᵐ w ∂P.prod P, ∀ (t : Time) (h : ℝ),
      IsGreatest ((fun q : History => h*q.displacement-q.cost (v 0)) ''
          {q | FromZero t (Prod.map (Cell.stored N M) (Cell.stored N M) w) q})
        (excess N M v h t w.2) := by
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := P)).ae
    ((Cell.search_event hm.1).mono fun _ h => h.1)] with w hw t h
  have hg := score_greatest hw (M w.2) (Cell.stored N M w.1) t h
  have he : ∀ q : History, FromZero t (Prod.map (Cell.stored N M) (Cell.stored N M) w) q →
      h*q.displacement-q.cost (v 0) = h*q.displacement+q.reward-(t:ℝ)*v 0 := fun q hq => by
    rw [History.cost,Diameter.panel_duration hq.1]
    ring
  constructor
  · obtain ⟨q,hq,hs⟩ := hg.1
    exact ⟨q,hq,(he q hq).trans (congrArg (· - (t:ℝ)*v 0) hs)⟩
  · rintro _ ⟨q,hq,rfl⟩
    exact (he q hq).trans_le (sub_le_sub_right (hg.2 ⟨q,hq,rfl⟩) _)

end TetrominoDeposition.Shells.Tilted
