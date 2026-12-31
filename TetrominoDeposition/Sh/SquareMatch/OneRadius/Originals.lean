/- Le Chen. Two tests suffice for the original windows, at every passing scale. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Catch

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.SquareMatch.Join

open Shells Exchange Graphical Anchor
open Shells.Lines (Datum Allowed)
open Exchange.Match (stripStart stripSpan stripLines owner assigned seen hole)
open Cell (Tag fillAt)
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies)
open Cuts (Data)

universe u

open Vacancy (Trial)
open Shells.Variables (time_mono nearTime nearSite Visit)
open scoped NNReal

variable {s : Trial} {X : AxisZ} {a b c : Layer} {p q : History}
  {S : Scales} {v r L τ R w h D : ℝ}

open Shells.CuttingPlanarity
variable {opt : ZeroOption} {J : Bool} {m : ℤ} {x : ℝ}

variable {i j k l : ℤ} {K A δ η W B : ℝ}

open Shells.Variables (earlier before_layer after_layer)
variable {E : Match.Bounds} {Φ : Finset (ℝ × ℝ × ℝ)}

def originalTests (E : Match.Bounds) (w : ℝ) : Finset (ℝ × ℝ × ℝ) :=
  {(1,1,w/4),(E.bound 1 1,1,1/4)}

lemma tests_ok (E : Match.Bounds) (hw : 0 < w) :
    ∀ φ ∈ originalTests E w, 1 ≤ φ.1 ∧ 1 ≤ φ.2.1 ∧ 0 < φ.2.2 := by
  intro φ hφ
  simp only [originalTests,Finset.mem_insert,Finset.mem_singleton] at hφ
  rcases hφ with rfl|rfl
  · exact ⟨le_rfl,le_rfl,by dsimp; positivity⟩
  exact ⟨E.one_le le_rfl le_rfl,le_rfl,by norm_num⟩

def slackLimit (S : Scales) (E : Match.Bounds) (w : ℝ) : ℝ :=
  min (w/4) (min (E.δ (E.bound 1 1) 1 (1/4) / 2) (S.t₀ / S.W S.t₀))

lemma slack_pos {g : ℝ → ℝ} (hS : S.Physical g) (E : Match.Bounds) (hw : 0 < w) :
    0 < slackLimit S E w := by
  have he := E.pos _ 1 (1/4) (E.one_le le_rfl le_rfl) le_rfl (by norm_num)
  exact lt_min (by positivity) (lt_min (half_pos he) (div_pos hS.t₀_pos (hS.W_pos hS.t₀_pos)))

lemma originals {g : ℝ → ℝ} (hS : S.Physical g) (hD : 1 ≤ D)
    (hw : w ∈ Ioo 0 (1/4)) (hh : h ∈ Ioo 0 (1/16)) (hd : h ≤ E.δ 1 1 (w/4))
    (ht : τ ≤ slackLimit S E w) (hΦ : originalTests E w ⊆ Φ) :
    Originals E Φ S v D w h τ := by
  obtain ⟨T,hT,hB⟩ := Tilted.large_scale hS 4
  refine ⟨T,hT,?_⟩
  intro r hr L R X s _ hL hp hX hs
  have hr' := hT.trans hr
  have hpos := hS.t₀_pos.trans_le hr'
  have hW := hS.W_pos hpos
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp ht
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₂
  have hz : τ*S.W r ≤ r := by
    calc
      _ ≤ S.t₀ / S.W S.t₀ * S.W r := mul_le_mul_of_nonneg_right h₄ hW.le
      _ ≤ S.t₀ / S.W S.t₀ * (r/S.t₀ * S.W S.t₀) := mul_le_mul_of_nonneg_left
        (hS.upperWidth le_rfl hr') (div_pos hS.t₀_pos (hS.W_pos hS.t₀_pos)).le
      _ = r := by
        have := hS.t₀_pos
        have := hS.W_pos hS.t₀_pos
        field_simp
  have hq := hp.2.2.2
  have hc := (hq (E.bound 1 1,1,1/4) (hΦ (by simp [originalTests]))).2.1
  have hq' := (hq (1,1,w/4) (hΦ (by simp [originalTests]))).2.2.1
  have he := E.pos _ 1 (1/4) (E.one_le le_rfl le_rfl) le_rfl (by norm_num)
  have z : AtScale S v r R w h τ (E.bound 1 1) (E.δ 1 1 (w/4)) (w/4) X :=
    ⟨hpos,hB r hr,hW,E.one_le le_rfl le_rfl,hw,h₁,hz,hh,hd,le_rfl,hq',
      _,_,he,by linarith,hc⟩
  exact ⟨fits hpos hh hs.room.1 hs.room.2.1 hs.valid,
    z.catch_all ⟨hs.valid,hs.quiet,hp.2.1,hX⟩ hs hD hL⟩

end TetrominoDeposition.Sh.SquareMatch.Join
