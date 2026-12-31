/-
Le Chen. I10h IV.3, part A. The bad event of one start bin. Book, Chapter 20. Adapts
Shells.Diameter.ExcessDef and BinsTail to the payments of the bar.
-/
module

public import TetrominoDeposition.Sh.UprightDiameter.PartsTarget
public import TetrominoDeposition.Sh.UprightExposure.Reader
public import TetrominoDeposition.Shells.Diameter.ExcessDef
public import TetrominoDeposition.Shells.PanelShift.Closure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.Priced

open Cell (AxisZ)
open Shells
open Shells.PanelShift
open Shells.Diameter (Visible Script readSet readHistory)

variable {X Y : AxisZ} {a a₂ t b v w z u : ℝ}

/-- Some history on the panel starts in the bin [z, z + w) and has
|d|/(2w) - cost/b above u. -/
def Excess (b v w a t z u : ℝ) (X : AxisZ) : Prop :=
  ∃ p : History, Diameter.panel a t X p ∧ (p.start:ℝ) ∈ Ico z (z + w) ∧
    u < |(p.displacement:ℝ)| / (2*w) - cost v p / b

/-- Measurable on regular axes: a history is one of countably many scripts,
and the payment of a script does not depend on the clocks. -/
theorem excess_reader (b v w a t z u : ℝ) : ∃ A, Reads (Excess b v w a t z u) A := by
  let x := before a
  let y := before (a+t)
  have H : Visible (id : AxisZ → AxisZ) (fun X => ∃ k : Script, X ∈ readSet x y k ∧
      (((readHistory x y k X).start:ℝ) ∈ Ico z (z + w) ∧
        u < |((readHistory x y k X).finish:ℝ) - (readHistory x y k X).start| / (2*w) -
          (v*t - Trace.scriptReward k) / b)) := by
    refine Visible.ex fun k => (Visible.of_meas (Diameter.readSet_meas x y k)).and
      (Visible.of_meas ?_)
    have hs : Measurable (fun X => ((readHistory x y k X).start:ℝ)) :=
      (measurable_of_countable (fun i : ℤ => (i:ℝ))).comp (Diameter.read_start x y k)
    have hf : Measurable (fun X => ((readHistory x y k X).finish:ℝ)) :=
      (measurable_of_countable (fun i : ℤ => (i:ℝ))).comp (Diameter.read_finish x y k)
    have hd : Measurable (fun X =>
        |((readHistory x y k X).finish:ℝ) - (readHistory x y k X).start|) :=
      continuous_abs.measurable.comp (hf.sub hs)
    exact (hs measurableSet_Ico).inter (measurableSet_lt measurable_const
      ((hd.div_const _).sub measurable_const))
  obtain ⟨A,hA,h⟩ := H
  have value {X : AxisZ} (k : Script) (hp : Diameter.panel a t X (readHistory x y k X)) :
      |((readHistory x y k X).displacement:ℝ)| / (2*w) - cost v (readHistory x y k X) / b =
        |((readHistory x y k X).finish:ℝ) - (readHistory x y k X).start| / (2*w) -
          (v*t - Trace.scriptReward k) / b := by
    rw [cost,Diameter.panel_duration hp,Trace.reward_read,History.displacement,Int.cast_sub]
  refine ⟨A,hA,fun X hX => (h X hX).trans ⟨?_,?_⟩⟩
  · rintro ⟨k,hk,hz,hu⟩
    have hp : Diameter.panel a t X (readHistory x y k X) := (Diameter.readHistory_iff hX).mpr ⟨k,hk,rfl⟩
    exact ⟨_,hp,hz,by rwa [value k hp]⟩
  · rintro ⟨p,hp,hz,hu⟩
    obtain ⟨k,hk,rfl⟩ := (Diameter.readHistory_iff hX).mp hp
    exact ⟨k,hk,hz,by rwa [value k hp] at hu⟩

/-- The carried history keeps its payment. -/
lemma panel_carry (h : ∀ s ∈ Ico 0 t, ∀ k, Launch X (a+s) k ↔ Launch Y (a₂+s) k)
    {p : History} (hp : Diameter.panel a t X p) : Diameter.panel a₂ t Y (carry (a₂-a) p) := by
  have hr : a+(a₂-a) = a₂ := add_sub_cancel _ _
  have hf : (carry (a₂-a) p).first = before a₂ := by
    change slide _ p.first = _
    rw [hp.2.1,slide_before,hr]
  have hl : (carry (a₂-a) p).last = before (a₂+t) := by
    change slide _ p.last = _
    rw [hp.2.2,carry_last,hr]
  refine ⟨⟨?_,?_,slide_le.mpr hp.1.2.2.1,carry_ordered _ hp.1.2.2.2.1,
    carry_correct hr h hp,carry_complete hr h hp⟩,hf,hl⟩
  · rw [hf]; exact .inl rfl
  · rw [hl]; exact .inl rfl

lemma excess_move (h : ∀ s ∈ Ico 0 t, ∀ k, Launch X (a+s) k ↔ Launch Y (a₂+s) k)
    (hX : Excess b v w a t z u X) : Excess b v w a₂ t z u Y := by
  obtain ⟨p,hp,hz,hu⟩ := hX
  refine ⟨_,panel_carry h hp,hz,?_⟩
  have hf : (carry (a₂-a) p).finish = p.finish := carry_site _ p p.last
  have hc : cost v (carry (a₂-a) p) = cost v p := by
    rw [cost,carry_duration,Trace.Meet.translate_pay]; rfl
  have hd : (carry (a₂-a) p).displacement = p.displacement := by
    rw [History.displacement,hf]; rfl
  rwa [hc,hd]

lemma excess_iff (h : ∀ s ∈ Ico 0 t, ∀ k, Launch X (a+s) k ↔ Launch Y (a₂+s) k) :
    Excess b v w a t z u X ↔ Excess b v w a₂ t z u Y :=
  ⟨excess_move h,excess_move fun s hs k => (h s hs k).symm⟩

end TetrominoDeposition.Sh.Upright.Priced
