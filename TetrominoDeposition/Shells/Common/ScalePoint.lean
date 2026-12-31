/-
Le Chen. Ruling out high scores by the ordinary slab estimate. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.ScaleInstant
public import TetrominoDeposition.Shells.Interior.ExitOne
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
open Variables (Scales Shape)

open Interior (CostComparison exitError exit_error_pos exit_allowance allowance)

variable {S : Scales} {v : ℝ → ℝ} {F : Shape} {B₀ C w r u b y : ℝ}
  {X : AxisZ} {p : History} {k : ℕ}

private lemma scale_near {z : ℤ} (hz : z ∈ siteWindow y (S.W r)) (hw : 1 ≤ S.W r) :
    |(z:ℝ) - (⌊y⌋:ℤ)| ≤ 2*S.W r := by
  have ha := abs_le.mp (show |(z:ℝ)-y| ≤ S.W r from hz)
  exact abs_le.mpr (by constructor <;> linarith [Int.floor_le y,Int.lt_floor_add_one y])

/-- Only the lower cost estimate is used. Choosing the integer just
below the centre suffices for the spatial term in the allowance. -/
lemma scale_no_success (h : S.Physical v) (hf : F.Valid S v B₀)
    (hC : 1 ≤ C) (hk : 1 ≤ k) (hw : 1 ≤ w)
    (hr : S.t₀ ≤ r) (hB : 1 ≤ S.B r) (hW : 1 ≤ S.W r) (hb : b ≤ r/2)
    (hc : CostComparison S (v 0) F (1/8) C k u r ⌊y⌋ w X)
    (hs : Success (v 0) u (u+b) (S.W r) ((exitError S 2 C w k + 2)*S.B r) y X p) :
    False := by
  obtain ⟨hp,hl,hu,hwnd,hscore⟩ := hs
  have ha : u ≤ time p.first := Prod.Lex.monotone_fst _ _ hl
  have hd : time p.last ≤ u+b := Prod.Lex.monotone_fst _ _ hu
  have hd' : time p.last ≤ u+r := by linarith only [hd,hb,h.t₀_ge,hr]
  have ht : time p.first ≤ time p.last := Prod.Lex.monotone_fst _ _ hp.2.2.1
  have h₂ : (0:ℝ) < 2 := by norm_num
  rcases ht.eq_or_lt with he|he
  · have hE : 0 < exitError S 2 C w k := exit_error_pos h h₂ hw hC
    linarith only [hscore,scale_instant hp he (v 0),hB,
      mul_pos hE (zero_lt_one.trans_le hB)]
  have hnear := scale_near (hwnd p.last ⟨hp.2.1,hp.2.2.1,le_rfl⟩) hW
  have hlen : p.duration ≤ r := by unfold History.duration; linarith
  have he' := exit_allowance (i := p.start) (j := p.finish) (y := (⌊y⌋:ℤ))
    h h₂ hw hC hk hr hlen
    ((min_le_right _ _).trans hnear)
  have hlow := (hc p.first p.last hp.1 hp.2.1 ha hd' he p.start p.finish).1 p
    ⟨⟨hp,rfl,rfl⟩,rfl,rfl⟩
  have hnn := hf.nonneg p.duration ((p.finish:ℝ)-p.start) (sub_nonneg.mpr he.le)
  unfold History.centered at hscore
  unfold History.cost at hlow
  unfold History.duration at hscore hlow hnn he'
  linarith only [hscore,hlow,hnn,he',hB]

end TetrominoDeposition.Shells.Common
