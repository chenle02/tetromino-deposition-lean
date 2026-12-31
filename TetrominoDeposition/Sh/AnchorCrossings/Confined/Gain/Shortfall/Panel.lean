/- Le Chen. IV.1. Compare each panel history to one initial flat score. Book, Chapters 16 and
20. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.ReturnTarget
public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.World
public import TetrominoDeposition.Sh.Duration.GradientShift
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Crossing.Confined.Shortfall

open Graphical Shells

/-- Move the time window back to [−t,0). The path payment counts
decisions, so equality of the move words preserves the payment. -/
lemma payment {n : Counts} {X : Cell.AxisZ} {t : Time} {a : ℝ}
    (hn : good n) (ha : Slab.III2.Plane.Aligned n X (a+t))
    {q : History} (hq : Diameter.panel a t X q) :
    Anchor.pay q ≤ run 1 n full 0 0 t q.start := by
  have he : ∀ s ∈ Ico 0 (t:ℝ), ∀ z, Launch X (a+s) z ↔
      Launch (Anchor.axis n) (-(t:ℝ)+s) z := by
    intro s hs z
    have h := ha (-(t:ℝ)+s) (by linarith [hs.2]) z
    rw [show -(t:ℝ)+s+(a+t) = a+s by ring] at h
    exact h.symm
  obtain ⟨p,hp,hstart,_,hword,_,_⟩ :=
    panelShift X (Anchor.axis n) a (-(t:ℝ)) t t.coe_nonneg he q hq
  have hpath : Anchor.path n (Anchor.pre t) (Anchor.pre 0) p := by
    change p.Across (Anchor.axis n) none (before (-(t:ℝ))) (before (-((0:Time):ℝ)))
    simpa only [NNReal.coe_zero,neg_zero,neg_add_cancel,Diameter.panel] using hp
  have hpay : Anchor.pay p = Anchor.pay q := by
    have hlen := congrArg List.length hword
    simp only [History.word,List.length_map] at hlen
    rw [Anchor.pay,Anchor.pay,hlen]
  have hmove : moves 1 n full 0 q.start (Ioc 0 t) q.word p.finish (Anchor.pay q) :=
    (Anchor.moves_iff hn bot_le).mpr ⟨p,hpath,hstart,rfl,hword,hpay⟩
  exact (run_max hn (0 : Profile ℝ)).2
    ⟨p.finish,Anchor.pay q,q.word,hmove,(zero_add _).symm⟩

/-- One cap on the shifted flat profile works for all such histories,
regardless of their terminal sites or the range they visit. -/
lemma lower {n : Counts} {X : Cell.AxisZ} {t : Time} {a v δ B : ℝ} {y : ℤ}
    (hn : good n) (ha : Slab.III2.Plane.Aligned n X (a+t))
    (hcap : ∀ i : ℤ, |(i:ℝ)| ≤ B^2 →
      run 1 (shift y n) full 0 0 t i ≤ (t:ℝ)*v - δ*B)
    {q : History} (hq : Diameter.panel a t X q) (hstart : |(q.start:ℝ)-y| ≤ B^2) :
    δ*B ≤ Refill.cost v q := by
  have h := hcap (q.start-y) (by simpa only [Int.cast_sub] using hstart)
  have htr : run 1 (shift y n) full 0 0 t (q.start-y) = run 1 n full 0 0 t q.start := by
    have hshift := Duration.run_translate hn t 0 y (q.start-y)
    rw [sub_add_cancel] at hshift
    exact hshift
  rw [htr] at h
  have hd : q.duration = t := by
    rw [History.duration,hq.2.1,hq.2.2]
    simp [time,Shells.before]
  rw [Refill.cost,hd]
  linarith only [h,payment hn ha hq]

end TetrominoDeposition.Sh.Crossing.Confined.Shortfall
