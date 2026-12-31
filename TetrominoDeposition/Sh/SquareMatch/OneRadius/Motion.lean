/- Le Chen. Conditioning on a cut and obtaining motion of the whole suffix. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Bridge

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

/-- Two of the tests on the unmodified assignment. The connection
test is used only to eliminate the option at the cut. -/
structure AtScale (S : Scales) (v r R w h τ K δ η : ℝ) (X : AxisZ) : Prop where
  pos : 0 < r
  big : 4 ≤ S.B r
  width : 0 < S.W r
  one : 1 ≤ K
  window : w ∈ Ioo 0 (1/4)
  slack : τ ≤ w/4
  small : τ * S.W r ≤ r
  short : h ∈ Ioo 0 (1/16)
  delta : h ≤ δ
  error : η ≤ w/4
  long : LongPaths X v r (S.W r) (S.B r) 8 1 K δ η R
  connect : ∃ A d : ℝ, 0 < d ∧ 2*τ ≤ d ∧
    Connections X v r (S.W r) (S.B r) 8 K (1/16) A d (1/4)

lemma rest_age (hs : s.Valid) : (s.rest : ℝ) = s.T - s.o.1 := by
  rw [Trial.rest,NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.mpr hs.2.2.2.le),
    Real.coe_toNNReal _ hs.2.2.1.le]

lemma at_zero (hr : 0 < r) : nearTime (8*r) (after 0) := by
  change |(0 : ℝ)| ≤ _
  rw [abs_zero]
  positivity

lemma near_start (i : ℤ) (hi : |(i : ℝ) - s.o.2| ≤ W) : nearSite W (i - s.o.2) := by
  simpa only [nearSite,Int.cast_sub] using hi

namespace AtScale

variable (z : AtScale S v r R w h τ K δ η X)
include z

lemma slack_B : τ * S.B r ≤ (1/4)*S.B r := by
  exact mul_le_mul_of_nonneg_right (by linarith [z.window.2,z.slack]) (by linarith [z.big])

lemma slack_W : τ * S.W r ≤ 1*S.W r := by
  exact mul_le_mul_of_nonneg_right (by linarith [z.window.2,z.slack]) z.width.le

lemma suffix (H : Around s X) (u : s.Runs opt J p m q x)
    (ho : opt ∈ sixOptions) (hx : s.best J - 5*L ≤ x) (hs : Ready S r L τ R s)
    (hL : 5*L ≤ τ*S.B r) :
    Controlled (localPath s q) v (8*r) (K*S.W r) (K*S.B r) (δ*r) (η*S.W r) := by
  have hq := suffix_path H u
  have hn : nearSite (τ*S.W r) (localPath s q).start :=
    near_start _ ((hs.options _ ho _ _ _ _ _ u).2 hx).2.2
  have hd : (localPath s q).duration = s.rest := by
    rw [History.duration,hq.2.1,hq.2.2]
    exact sub_zero _
  have ht : (s.rest : ℝ) ≤ R := by
    rw [rest_age hs.valid]
    linarith [hs.room.2.2,hs.valid.2.2.1]
  have hl : (localPath s q).On none (after 0) :=
    ⟨after_layer _ _,hq.2.1.le,(zero_last s).trans hq.2.2.symm.le⟩
  refine z.long _ (by linarith [hs.room.2.1,z.pos]) (hd.le.trans ht)
    (by rw [hq.2.1]; exact le_rfl) (by rw [hq.2.2]; exact s.rest.coe_nonneg)
    (near_suffix H u ho hx hs hL (by linarith [z.slack_B,z.big]) v)
    (le_trans hn (z.small.trans (by linarith [hs.room.2.1,z.pos])))
    ⟨_,hl,at_zero z.pos,?_⟩
  rw [← hq.2.1,site_initial hq.1]
  exact le_trans hn z.slack_W

end AtScale

end TetrominoDeposition.Sh.SquareMatch.Join
