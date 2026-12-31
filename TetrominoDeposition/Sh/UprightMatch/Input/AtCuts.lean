/-
Le Chen. T:sh-order, I14c, the input of J2. Test 2 and the two
witnesses in one original, at every radius of the size.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Input.Design
public import TetrominoDeposition.Sh.UprightMatch.Bridge
public import TetrominoDeposition.Sh.UprightMatch.System
public import TetrominoDeposition.Sh.UprightPositiveCutsProofBulk
public import TetrominoDeposition.Sh.UprightPositiveCutsProofScales
public import TetrominoDeposition.Sh.Swap.MassProofData
public import TetrominoDeposition.Sh.Swap.MassProofOne

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.Upright.Matching.Build

open Shells Exchange Graphical
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies Tag fillAt)
open Upright.Cuts (Data eta)

universe u

open Upright.Refill.First (group)

variable {S : Scales} {g : ℝ → ℝ} {ρ ζ τ : ℝ}

/-- The range of the exponents in J2. -/
def InRange (B : Swap.Setting) : Prop :=
  B.ρ ∈ Ioo 0 (1/2) ∧ B.ζ ∈ Ioc 0 B.ρ ∧ B.a ∈ Ioc 0 (eta B.S * min (B.ρ/16) (B.ζ/8))

lemma eta_pos (hs : S.Physical g) : 0 < eta S :=
  lt_min hs.a_pos (by linarith [hs.b_lt])

lemma regime {t : Swap.Trial} (hs : t.B.S.Physical g) (hr : InRange t.B) (hn : 1 ≤ (t.n : ℝ))
    (hl : t.Allowed) (k : Bool) : Refill.Regime t.B.S t.B.ρ t.B.ζ (data t k) := by
  obtain ⟨hρ,hζ,ha⟩ := hr
  have hz : t.B.ζ < 1/2 := hζ.2.trans_lt hρ.2
  have hT : ((data t k).H : ℝ) = Swap.horizon t.B.ζ t.n := Swap.Restore.hor_time hn hζ.1
  have he := (eta_pos hs).le
  refine ⟨⟨hn,?_,?_,⟨ha.1.le,?_⟩,(hl k).1,?_⟩,⟨hT,?_⟩,?_⟩
  · rw [hT]
    exact Swap.Restore.hor_one hn hζ.1
  · rw [hT]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith : 1+t.B.ζ ≤ 4)
  · refine ha.2.trans ?_
    rw [div_eq_mul_one_div (eta t.B.S)]
    exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (by linarith)) he
  · intro i
    refine ⟨((hl k).2 i).1,le_trans (le_of_eq ?_) ((hl k).2 i).2.1,((hl k).2 i).2.2⟩
    change 1/4 * (t.n : ℝ)^(-t.B.a) * t.B.S.W t.n = _
    ring
  · refine ha.2.trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) he
  · refine ha.2.trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) he

/-- Test 2 at all radii of the size and one pair of witnesses. -/
def Usable (S : Scales) (ρ τ L : ℝ) (d : Data) (m : Counts) (o : Cut) : Prop :=
  (∀ j ∈ Refill.scales ρ d.n, Ready S (radius j) L τ (d.n^(6 : ℝ)) d m o) ∧
    ∃ p a, Witnesses d m o L p a

/-- The two ordered contenders are witnesses with their own offers. -/
lemma witnesses (paths : UprightPaths.{u}) {d : Data} {m : Counts} {o : Cut} {L : ℝ}
    {p : Bool → History} (ha : Windows.Admissible (Refill.system d m o))
    (hw : Refill.WitnessPair d m o L p) : ∃ a, Witnesses d m o L p a := by
  have key (J : Bool) : ∃ u, d.offers J (p J).start (p J).finish u ∧
      Windows.best (Refill.system d m o) J - L ≤ u + pay (p J) := by
    have h : d.near m J L (p J) := by
      cases J
      · exact hw.2.1.1
      · exact hw.1.1
    obtain ⟨-,_,M,⟨u,hu,rfl⟩,hM,hl⟩ := h
    have := hM.unique (MatchPort.about_top (MatchPort.able paths ha) J)
    exact ⟨u,hu,by linarith⟩
  choose a h using key
  exact ⟨a,hw,h⟩

theorem usable (paths : UprightPaths.{u}) (hs : S.Physical g) (hr : ρ ∈ Ioo 0 (1/2))
    (hz : ζ ≤ 1) (ht : 0 < τ) :
    ∀ᶠ n : ℝ in atTop, ∀ d : Data, d.n = n → Refill.Regime S ρ ζ d →
    ∀ m : Counts, ∀ o ∈ bulk d.n d.H ρ, ∀ L ε : ℝ, 0 < L → ε ≤ τ/5 →
      Refill.Small S ρ L ε d m o → Usable S ρ τ L d m o := by
  filter_upwards [eventually_ge_atTop 2,Refill.First.room hr.1 hr.2,
    Refill.First.allowed_sites hs] with n hn hroom hsites
  rintro d rfl hd m o ho L ε hL hε ⟨hA,p,hw,hopt⟩
  refine ⟨fun j hj => ?_,p,witnesses paths hA hw⟩
  have hp : 0 < radius j := by unfold radius; positivity
  have hB := (hs.pos _ hp).le
  obtain ⟨hl,opts⟩ := hopt j hj
  have h₁ := mul_le_mul_of_nonneg_right (show ε ≤ τ by linarith) hB
  have h₂ := mul_le_mul_of_nonneg_right (show ε ≤ τ by linarith) (hs.W_pos hp).le
  have h₃ := mul_le_mul_of_nonneg_right hε hB
  obtain ⟨left,right⟩ := hroom d.H hd.1.2.1 o ho j hj
  have site := Refill.First.translated hd hz hn ho (hsites d rfl hd.1)
  refine ⟨hA,⟨hL,by linarith⟩,⟨by linarith,by linarith,?_⟩,⟨site true,?_⟩,?_⟩
  · exact hd.1.2.2.1.trans (Real.rpow_le_rpow_of_exponent_le hd.1.1 (by norm_num))
  · exact site false ⟨0,one_pos⟩
  · intro s opt ho J q c hc
    obtain ⟨g1,g2⟩ := opts opt ho J q c hc
    exact ⟨g1.trans (add_le_add_right h₁ _),fun hs a ha ht => (g2 hs a ha ht).trans h₂⟩

end TetrominoDeposition.Sh.Upright.Matching.Build
