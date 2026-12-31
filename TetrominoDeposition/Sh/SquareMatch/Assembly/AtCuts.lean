/- Le Chen. The hypotheses at a retained cut, uniformly in the radius. -/
module

public import TetrominoDeposition.Sh.SquareMatch.Assembly.Design
public import TetrominoDeposition.Sh.PositiveCuts.Bulk
public import TetrominoDeposition.Sh.PositiveCuts.Scales
public import TetrominoDeposition.Sh.Swap.MassProofPair
public import TetrominoDeposition.Sh.Swap.MassProofOne

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.SquareMatch.Build

open Shells Exchange Graphical
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies)
open Cuts (Data)

universe u

open Anchor Swap.Restore
open scoped NNReal

variable {S : Scales} {g : ℝ → ℝ} {ρ ζ c₁ a τ : ℝ}

lemma through_mono {m : Counts} {T : Time} {A : Sources} {b : Layer} {x : ℤ}
    {L H : ℝ} {p : History} (h : L ≤ H) (hp : Vacancy.Through m T A b x L p) :
    Vacancy.Through m T A b x H p := by
  obtain ⟨h1,h2,i,h3,h4,h5,h6,h7⟩ := hp
  exact ⟨h1,h2,i,h3,h4,h5,h6,h7.trans h⟩

lemma regime {t : Swap.Trial} (hs : t.B.S.Physical g)
    (hr : Swap.Range t.B.S c₁ t.B.ρ t.B.ζ t.B.a) (hn : 1 ≤ (t.n : ℝ))
    (hl : t.Allowed) (k : Bool) : Refill.Regime t.B.S t.B.ρ t.B.ζ (specimen t k) := by
  refine ⟨allowed hs hr hn (hl k),late hs hr hn _,?_⟩
  change t.B.a ≤ _
  exact (early hs hr).trans (by linarith)

/-- The cap dominates the witness deficits. The factor five is also needed
when testing the six options, hence the choice of error at most τ/5. -/
def Usable (S : Scales) (ρ τ : ℝ) (d : Data) (m : Counts) (o : Cut) (L : ℝ) : Prop :=
  ∀ j ∈ Refill.scales ρ d.n,
    5*L ≤ τ*S.B (radius j) ∧
    Ready S (radius j) L τ (d.n^(6 : ℝ)) (Refill.trial d m o)

theorem usable (hs : S.Physical g) (hr : ρ ∈ Ioo 0 (1/2)) (hz : ζ ≤ 1) (ht : 0 < τ) :
    ∀ᶠ n : ℝ in atTop, ∀ d : Data, d.n = n → Refill.Regime S ρ ζ d →
    ∀ m : Counts, good m → ∀ o ∈ bulk d.n d.T ρ, d.contributes m o →
    ∀ L ε : ℝ, ε ≤ τ/5 → Refill.Small S ρ L ε d m o → Usable S ρ τ d m o L := by
  filter_upwards [eventually_ge_atTop 2,Refill.room hr.1 hr.2,Refill.allowed_sites hs]
    with n hn hroom hsites
  rintro d rfl hd m hm o ho hco L ε hε ⟨hw,hopt⟩ j hj
  have hp : 0 < radius j := by unfold radius; positivity
  have hB := (hs.pos _ hp).le
  obtain ⟨hl,opts⟩ := hopt j hj
  have h₁ := mul_le_mul_of_nonneg_right (show ε ≤ τ by linarith) hB
  have h₂ := mul_le_mul_of_nonneg_right (show ε ≤ τ by linarith) (hs.W_pos hp).le
  have hT := hd.1.2.1
  obtain ⟨left,right⟩ := hroom d.T hT o ho j hj
  have he : (o.1.toNNReal : ℝ) = o.1 := Real.coe_toNNReal _ hco.1.1.le
  have he' : o.1.toNNReal ≤ d.T := Real.toNNReal_le_iff_le_coe.mpr hco.1.2.le
  refine ⟨?_,⟨hm,fun i _ => (hd.1.2.2.2.2.2 i).1,hco.1⟩,hco.2.1,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_right hε hB]
  · change 8*radius j ≤ o.1
    linarith
  · change 8*radius j ≤ ((d.T - o.1.toNNReal : ℝ≥0) : ℝ)
    rw [NNReal.coe_sub he',he]
    linarith
  · exact hd.1.2.2.1.trans (Real.rpow_le_rpow_of_exponent_le hd.1.1 (by norm_num))
  · intro J
    apply Refill.translated hd hz hn ho (hsites d rfl hd.1)
    cases J <;> simp [Refill.trial,Vacancy.Trial.cls]
  · obtain ⟨h,p,q,hp',hq,ha⟩ := hw
    exact ⟨h,p,q,through_mono (hl.trans h₁) hp',through_mono (hl.trans h₁) hq,ha⟩
  · intro opt hopt J p i q v h
    obtain ⟨hv,hpos⟩ := opts opt hopt J p i q v h
    refine ⟨hv.trans (add_le_add_right h₁ _),fun hnear => ?_⟩
    obtain ⟨u,v',w⟩ := hpos hnear
    exact ⟨u.trans h₂,v'.trans h₂,w.trans h₂⟩

end TetrominoDeposition.Sh.SquareMatch.Build
