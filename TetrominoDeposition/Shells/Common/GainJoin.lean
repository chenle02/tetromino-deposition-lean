/-
Le Chen. Returning to the same integer site at every panel boundary. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.PanelLaw
public import TetrominoDeposition.Shells.Interior.PackJoin
public import TetrominoDeposition.Shells.Interior.CylConfined
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
open Variables (Scales)

open Diameter (Gain panel)

variable {S : Scales} {X : AxisZ} {u s v d y W : ℝ} {k : ℕ} {i : ℤ}

private lemma turns (h : Cutting X) (hw : 0 < S.W s) (hk : 1 ≤ k)
    (hg : ∀ j < k, Gain S v (u+(j:ℕ)*s) s i 1 1 d X) :
    ∃ p, panel u (k*s) X p ∧ p.start = i ∧ p.finish = i ∧
      p.Confined none (siteWindow i (d*S.W s)) ∧ p.cost v ≤ -(k*S.B s) := by
  have hi : i ∈ siteWindow (i:ℝ) (1*S.W s) := by
    change |(i:ℝ)-i| ≤ _
    simpa using hw.le
  induction k, hk using Nat.le_induction with
  | base =>
    simpa using hg 0 (by decide) i hi i hi
  | succ k _ ih =>
    obtain ⟨p,hp,hs,hf,hp',hv⟩ := ih fun j hj => hg j (Nat.lt_succ_of_lt hj)
    obtain ⟨q,hq,hs',hf',hq',hv'⟩ := hg k (Nat.lt_succ_self _) i hi i hi
    have he := hf.trans hs'.symm
    obtain ⟨hr,hr'⟩ := Diameter.splice_two h hp hq he
    refine ⟨p.join q,?_,hs,hr'.trans hf',Interior.cyl_join h hp hq he hp' hq',?_⟩
    · unfold panel
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact hr
    · rw [Interior.Pack.join_cost (hp.2.2.trans hq.2.1.symm),Nat.cast_succ]
      linarith only [hv,hv']

lemma gain_join (h : Cutting X) (hw : 1 ≤ S.W s) (hk : 1 ≤ k)
    (hd : d+1 ≤ W)
    (hg : ∀ j < k, Gain S v (u+(j:ℕ)*s) s ⌊y⌋ 1 1 d X) :
    ∃ p, Success v u (u+k*s) (W*S.W s) (k*S.B s) y X p := by
  obtain ⟨p,hp,_,_,hc,hv⟩ := turns h (zero_lt_one.trans_le hw) hk hg
  refine ⟨p,hp.1,hp.2.1.ge,hp.2.2.trans_le (Diameter.splice_before_lt_after _).le,?_,?_⟩
  · intro c hl
    have hi := abs_le.mp (show |(p.site c:ℝ) - ⌊y⌋| ≤ d*S.W s from hc c hl)
    change |(p.site c:ℝ) - y| ≤ _
    apply abs_le.mpr
    have hW := mul_le_mul_of_nonneg_right hd (zero_le_one.trans hw)
    constructor <;> linarith only [hi.1,hi.2,hW,hw,Int.floor_le y,Int.lt_floor_add_one y]
  · rw [History.cost] at hv
    rw [History.centered]
    linarith only [hv]

end TetrominoDeposition.Shells.Common
