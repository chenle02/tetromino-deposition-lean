/- Le Chen. Sites and times of the eight ends used by the four traces. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Exit

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.SquareMatch.Join

open Shells Exchange Anchor
open Shells.Lines (Datum Allowed)
open Exchange.Match (stripStart stripSpan stripLines owner assigned seen hole)
open Cell (Tag fillAt)
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies)
open Cuts (Data)

universe u

open Exchange.Match (Bounds Radii Sizes)
variable {E : Bounds} {c : Radii E} {ξ ξ' : ℝ} {f : c.Wide ξ} {g : f.Fine ξ'} {a : g.Last}
  {S : Scales} {v r D h R : ℝ} {s sk sl t : Board} {q qk ql : Bool → History}
  {b bk bl : Bool → ℝ}
  {X : AxisZ} {Q : Set (ℝ × Tag)} {σ a₀ a₁ : Fin 4 → ℝ} {z : Walk} {J : Bool}

open Shells.Variables (time_mono nearTime nearSite earlier before_layer after_layer
  on_first on_last before_after)
open Shells.CuttingPlanarity
open Refill (cost)

lemma normalize {i j : ℤ} {d W : ℝ} (hw : 0 < W)
    (he : |(i : ℝ)/W - (j : ℝ)/W| ≤ d) : |(j : ℝ) - i| ≤ d*W := by
  rwa [← sub_div,abs_div,abs_of_pos hw,div_le_iff₀ hw,abs_sub_comm] at he

lemma site_of {i : ℤ} {d W k y : ℝ} (hw : 0 < W)
    (he : |(i : ℝ)/W - y| ≤ d) (hy : |y| ≤ k) : nearSite ((k+d)*W) i := by
  have h := abs_sub_abs_le_abs_sub ((i : ℝ)/W) y
  rw [abs_div,abs_of_pos hw] at h
  exact (div_le_iff₀ hw).mp (by linarith)

structure Passage (P : Stage a S v r D h R σ sk sl t X Q qk ql bk bl)
    (z : Walk) (J : Bool) where
  run : Walk.Runs sk t.axis J z
  val : z.value v ≤ classCost sk v J - ((∑ i, σ i) - 1)*S.B r
  x : Fin 4 → ℝ
  y : Fin 4 → ℝ
  index : ∀ i, Fin (stripLines i)
  parts : Portions r (z.encounters Q) Finset.univ x y
  trace : ∀ i, Walk.Trace z S v r c.Dc a.e (x i) (y i) i (σ i)
    (joint S v r sk sl qk ql bk bl i (index i))

lemma Stage.pass (P : Stage a S v r D h R σ sk sl t X Q qk ql bk bl)
    (hz : Walk.Runs sk t.axis J z)
    (hv : z.value v ≤ classCost sk v J - ((∑ i, σ i) - 1)*S.B r) :
    Nonempty (Passage P z J) := by
  obtain ⟨x,y,hp,hj⟩ := P.traced hz hv
  choose j hj using hj
  exact ⟨⟨hz,hv,x,y,j,hp,hj⟩⟩

variable {P : Stage a S v r D h R σ sk sl t X Q qk ql bk bl}

namespace Passage
variable (m : Passage P z J)
include m

abbrev i : Bool := cls (m.index 0)
abbrev j : Bool := cls (m.index 1)

lemma xin (k : Fin 4) : nearTime (8*r) (before (m.x k)) :=
  (Walk.times P.size.r_pos k (m.parts.begin_mem k)).1
lemma yin (k : Fin 4) : nearTime (8*r) (after (m.y k)) :=
  (Walk.times P.size.r_pos k (m.parts.end_mem k)).1

lemma xneg (k : Fin 4) (hk : k.val < 2) : m.x k < 0 :=
  (Walk.times P.size.r_pos k (m.parts.begin_mem k)).2.1.mp hk
lemma yneg (k : Fin 4) (hk : k.val < 2) : m.y k < 0 :=
  (Walk.times P.size.r_pos k (m.parts.end_mem k)).2.1.mp hk

lemma xpos (k : Fin 4) (hk : 2 ≤ k.val) : 0 < m.x k := by
  obtain ⟨_,h,h'⟩ := Walk.times P.size.r_pos k (m.parts.begin_mem k)
  exact lt_of_le_of_ne (le_of_not_gt (mt h.mpr hk.not_gt)) h'.symm

lemma ypos (k : Fin 4) (hk : 2 ≤ k.val) : 0 < m.y k :=
  (m.xpos k hk).trans_le (m.parts.end_le k)

lemma lx (k : Fin 4) (hk : k.val < 2) :
    z.position (before (m.x k)) = z.left.site (before (m.x k)) := ite_eq_left (m.xneg k hk).le

lemma ly (k : Fin 4) (hk : k.val < 2) :
    z.position (after (m.y k)) = z.left.site (after (m.y k)) := ite_eq_left (m.yneg k hk).le

lemma rx (k : Fin 4) (hk : 2 ≤ k.val) :
    z.position (before (m.x k)) = z.right.site (before (m.x k)) := ite_eq_right (m.xpos k hk).not_ge

lemma ry (k : Fin 4) (hk : 2 ≤ k.val) :
    z.position (after (m.y k)) = z.right.site (after (m.y k)) := ite_eq_right (m.ypos k hk).not_ge

lemma xbound (k : Fin 4) : nearSite (c.K₀*S.W r) (z.position (before (m.x k))) := by
  have h := (a.found P.one P.order).2.2.2.2.1
  exact le_trans (site_of P.hW (m.trace k).inp ((P.allowed k).1 (m.index k)).1)
    (mul_le_mul_of_nonneg_right h P.hW.le)

lemma ybound (k : Fin 4) : nearSite (c.K₀*S.W r) (z.position (after (m.y k))) := by
  have h := (a.found P.one P.order).2.2.2.2.1
  exact le_trans (site_of P.hW (m.trace k).out ((P.allowed k).1 (m.index k)).2.1)
    (mul_le_mul_of_nonneg_right h P.hW.le)

end Passage

end TetrominoDeposition.Sh.SquareMatch.Join
