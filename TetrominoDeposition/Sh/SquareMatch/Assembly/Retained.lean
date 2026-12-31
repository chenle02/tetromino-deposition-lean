/- Le Chen. One good cut and its mass, with all but a fiftieth of the tests. -/
module

public import TetrominoDeposition.Sh.SquareMatch.Assembly.Lift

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

variable {B : Swap.Setting} {F : Design} {M : Swap.Space} {g : ℝ → ℝ} {c₁ : ℝ}

def Meets (B : Swap.Setting) (F : Design) (d : Data) (m : Counts) (o : Cut) (j : ℕ) :=
  Refill.Tests B.S d m o (radius j) F.D₀ F.ξ F.ξ' B.w

def Accepted (B : Swap.Setting) (F : Design) (d : Data) (m : Counts) (o : Cut) :=
  Usable B.S B.ρ F.τ d m o (Refill.cap B.b₀ d.n) ∧
  Refill.Most B.ρ d.n (1/50) (Meets B F d m o)

def Retained (t : Swap.Trial) (F : Design) (k : Bool) (tot err : ℝ) :=
  single t k univ ≤ ENNReal.ofReal tot ∧
  ∃ U : Set (Cut × Clock), MeasurableSet U ∧ single t k Uᶜ ≤ ENNReal.ofReal err ∧
    ∀ x ∈ U, Accepted t.B F (specimen t k) (Swap.counts x.2) x.1

/-- The second moment of the uncut mass can use any positive power.
Take half the saving from the one-clock exceptional set. -/
theorem retained (hv : AnchorVacancyLaws.{u}) (hmass : AnchorCutMass.{u})
    (hg : Cuts.Speed.{u} g) (hs : B.S.Physical g) (hr : Swap.Range B.S c₁ B.ρ B.ζ B.a)
    (hm : M.Law) (hc : Chosen.{u} B F M (g 0)) :
    ∃ C K c : ℝ, 0 < C ∧ 0 < K ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ l : Bool → Ordered.Offers, let t : Swap.Trial := ⟨B,M,n,l⟩
        t.Allowed → ∀ k, Retained t F k (K*(n : ℝ)^(c/2)) (C*(n : ℝ)^(-c)) := by
  obtain ⟨C,c,n₀,hC,hc',hn₀,H⟩ := hc.meets
  obtain ⟨-,-,D,-,HH⟩ := hmass g B.S hg hs 4 (1/4) (by norm_num) (by norm_num)
  obtain ⟨-,-,-,mom,-⟩ := HH D le_rfl
  obtain ⟨K,n₁,hK,_,hK'⟩ := mom 2 (c/2) (by norm_num) (by positivity)
  have hρ : B.ρ ∈ Ioo 0 (1/2) := ⟨hr.1.1,(lt_min_iff.mp hr.1.2).1⟩
  have hζ := zeta hr
  have hτ := hc.tau
  have hsmall : ∀ᶠ n : ℝ in atTop, C*n^(-c) ≤ F.τ/5 := by
    filter_upwards [Ordered.absorb_power (C/(F.τ/5)) (show -c < (0:ℝ) by linarith)]
      with x hx
    rwa [div_mul_eq_mul_div,Real.rpow_zero,div_le_iff₀ (by positivity),one_mul] at hx
  have huse := usable hs hρ (by linarith [hζ.2] : B.ζ ≤ 1) hτ
  have tend : Tendsto Nat.cast atTop (atTop : Filter ℝ) := tendsto_natCast_atTop_atTop
  have : IsProbabilityMeasure (high.{u} M) := high_prob hm
  have hN := clocks.{u} hm
  refine ⟨C,K,c,hC,hK,hc',?_⟩
  filter_upwards [tend.eventually_ge_atTop n₀,tend.eventually_ge_atTop n₁,
    tend.eventually hsmall,tend.eventually huse] with n hn hn' hsmall' hu
  intro l t ha k
  let d := specimen t k
  have hn1 := hn₀.trans hn
  have ht : 0 < t.T := zero_lt_one.trans_le (hn1.trans (hor_one hn1 hζ.1))
  have hd := regime (t := t) hs hr hn1 ha k
  have hl := Refill.law hv hN hd.1
  obtain ⟨E,⟨_,_,herr,hgood⟩,hmost⟩ := H _ _ _ hN d hn hd
  have hfull := hl.total (hK' _ _ _ hN d hn' hd.1).2
  have hu' : ∀ᵐ x ∂Refill.mass (high.{u} M) countHigh d,
      x ∉ Refill.Discard B.ρ countHigh d E → Accepted B F d (countHigh x.2) x.1 := by
    filter_upwards [hl.contributes hN] with x hx
    intro h
    have ho : x.1 ∈ bulk d.n d.T B.ρ := by
      by_contra hnot
      exact h (Or.inl hnot)
    have he : x.2 ∈ E := by
      by_contra hnot
      exact h (Or.inr (Or.inl hnot))
    obtain ⟨hg',htest⟩ := hgood x.2 he
    exact ⟨hu d rfl hd _ hg' x.1 ho hx _ _ hsmall' (htest _ ho hx),hmost _ he _ ho hx⟩
  obtain ⟨U,hU,hb,hacc⟩ := keep herr hu'
  refine ⟨?_,liftCut ⁻¹' U,liftCut.measurable hU,
    (compare (t := t) hm ht ha k hU.compl).trans hb,fun x hx => hacc (liftCut x) hx⟩
  exact (compare (t := t) hm ht ha k (show MeasurableSet (univ : Set (Cut × Higher.{u})) from MeasurableSet.univ)).trans hfull

end TetrominoDeposition.Sh.SquareMatch.Build
