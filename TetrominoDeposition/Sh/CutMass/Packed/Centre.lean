/- Le Chen. A4. Join the high segment to the two old contact sites on the changed field. -/
module

public import TetrominoDeposition.Sh.CutMass.Packed.Best
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed

open Graphical Shells Anchor
open Shells.Variables (Scales)

open Addition (gain Segment)
open Shells.Count.Exc (Portion)
open Shells.CuttingPlanarity (cutting site_initial)

variable {n m : Counts} {d : Data} {v K r b h L : ℝ} {S : Scales} {z : Point}
  {A : Sources} {p q : History}

lemma confines {a x y : Layer} {J : Set ℤ} (hp : path m a x p) (hq : path m x y q)
    (he : p.finish = q.start) (hl : p.Confined none J) (hu : q.Confined none J) :
    (p.join q).Confined none J := by
  obtain ⟨hw,_,h₁,h₂⟩ := glue hp hq he
  rintro c ⟨hc,hc'⟩
  rw [hw.2.1,hw.2.2] at hc'
  rcases le_total c x with h|h
  · rw [h₁ c h]
    exact hl c (on_path hp hc ⟨hc'.1,h⟩)
  · rw [h₂ c h]
    exact hu c (on_path hq hc ⟨h,hc'.2⟩)

namespace Change

variable (C : Change S d n m v K r b h L z)
include C

lemma ends (hq : CorePiece d z b (S.W r) m q) :
    InBox d z r (S.W r) q.first q.start ∧ InBox d z r (S.W r) q.last q.finish := by
  have hle : time q.first ≤ time q.last := Prod.Lex.monotone_fst _ _ hq.1.2.1.2.2.1
  have hw : S.W r + 1 ≤ 4*S.W r := by linarith only [C.hw]
  obtain ⟨_,hs,ha,hb,_⟩ := hq.1
  exact ⟨⟨(C.face hs.1 ⟨ha,(add_le_add_left hle _).trans hb⟩).1,le_trans hq.2.1 hw⟩,
    ⟨(C.face hs.2.1 ⟨ha.trans (add_le_add_left hle _),hb⟩).1,le_trans hq.2.2 hw⟩⟩

lemma centre (hc : AtCentre S d n v K r z.1 z.2 A p)
    (hq : CorePiece d z b (S.W r) m q) :
    ∃ w, path m (lo d z r) (hi d z r) w ∧ w.start = p.site (lo d z r) ∧
      w.finish = p.site (hi d z r) ∧ gain v q - 2*(K*S.B r) ≤ gain v w ∧
      w.Confined none (siteWindow z.2 (K*S.W r)) := by
  have hall := hq.1.2.1
  obtain ⟨hs,ht⟩ := C.ends hq
  obtain ⟨l,hl,hl₀,hl₁,hl₂,hl₃⟩ := connect_mono C.old.1 C.new.1 C.add.1
    (hall.2.2.1.trans hall.2.2.2) le_rfl le_rfl (bridge hc hs).1
  obtain ⟨u,hu,hu₀,hu₁,hu₂,hu₃⟩ := connect_mono C.old.1 C.new.1 C.add.1
    (room C.hr C.hz).2.2.1 le_rfl le_rfl (bridge hc ht).2
  have hp := hq.1.1
  obtain ⟨hx,hf,_⟩ := glue hl hp hl₁
  have he := hf.trans hu₀.symm
  obtain ⟨hy,hy',_⟩ := glue hx hu he
  refine ⟨_,hy,hl₀,hy'.trans hu₁,?_,confines hx hu he (confines hl hp hl₁ hl₃ ?_) hu₃⟩
  · rw [gain_join hx hu,gain_join hl hp,gain_eq hl,gain_eq hu]
    linarith only [hl₂,hu₂]
  · intro a ha
    exact (hq.1.2.2.2.2 _ ha).trans
      (mul_le_mul_of_nonneg_right (by linarith only [C.hk]) (by linarith only [C.hw]))

end Change

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed
