/- Le Chen. R1. Positive cuts. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.PositiveCuts.Motion
public import TetrominoDeposition.Sh.PositiveCuts.Scales
public import TetrominoDeposition.Sh.AnchorShellsTarget
public import TetrominoDeposition.Exchange.TimesBulk

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Refill
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

variable {S : Scales} {g : ℝ → ℝ} {ρ ζ b e : ℝ}

lemma Most.mono {n : ℝ} {F G : ℕ → Prop} (h : Most ρ n e F)
    (imp : ∀ j ∈ scales ρ n, F j → G j) : Most ρ n e G := by
  refine ⟨h.1,le_trans ?_ h.2⟩
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1,fun hf => hj.2 (imp j hj.1 hf)⟩

/-- Room for both the actual origin and the neighbouring integer age. -/
lemma prepared (hs : S.Physical g) (hb : 0 < b) (hρ : ρ ∈ Ioo 0 (1/2)) (hz : ζ ≤ 1) :
    ∀ᶠ n : ℝ in atTop, ∀ d : Data, d.n = n → Regime S ρ ζ d →
      ∀ o ∈ bulk d.n d.T ρ, ∀ j ∈ scales ρ d.n,
        let r := radius j
        16 ≤ r ∧ 1 ≤ S.W r ∧ 5*cap b d.n ≤ S.B r ∧
        60*r ≤ o.1 ∧ o.1+60*r ≤ d.T ∧
        ∀ t : ℝ, |t-o.1| ≤ 1 → AnchorShell.Ready d (t,o.2) r := by
  have ha := hs.a_pos
  filter_upwards [room hρ.1 hρ.2,allowed_sites hs,
    cap_small hs hb (show 0 < S.a/4 by positivity) (by linarith),
    eventually_ge_atTop 2,(tendsto_rpow_atTop (show 0 < (1/2:ℝ) by norm_num)).eventually_ge_atTop 16]
    with n hn hu hc hn₂ hn₁₆
  rintro d rfl hd o ho j hj
  have hm := (radius_bounds hρ.1 hρ.2 hd.1.1 hj).2.2
  have hr := hn₁₆.trans hm
  obtain ⟨ht,hc',hB,hb'⟩ := hc _ hm
  have hW : 1 ≤ S.W (radius j) := by
    change 1 ≤ (S.B (radius j))^2
    nlinarith
  have hcap : 5*cap b d.n ≤ S.B (radius j) := by
    have hpow := Real.rpow_le_one_of_one_le_of_nonpos hd.1.1
      (show -(S.a/4) ≤ 0 by linarith)
    linarith [mul_le_mul_of_nonneg_right hpow (show 0 ≤ S.B (radius j) by linarith)]
  obtain ⟨h₁,h₂⟩ := hn _ hd.1.2.1 o ho j hj
  refine ⟨hr,hW,hcap,h₁,by linarith,fun t h => ?_⟩
  have ht' := abs_le.mp h
  exact ⟨show 58*radius j ≤ t by linarith,show t+58*radius j ≤ d.T by linarith,
    hd.1.2.2.1.trans (Real.rpow_le_rpow_of_exponent_le hd.1.1 (by norm_num)),
    translated (o := o) hd hz hn₂ ho (hu d rfl hd.1)⟩

lemma actual (hs : S.Physical g) (hρ : ρ ∈ Ioo 0 (1/2)) (hb : 0 < b)
    (hz : ζ ≤ 1) (hl : AnchorShell.Original.{u} S (g 0) ρ) (he : 0 < e) :
    ∃ Z K : ℝ, 1 ≤ Z ∧ 0 < K ∧
    ∀ w : ℝ, 0 < w → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
    ∃ n₀ : ℝ, 1 ≤ n₀ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ d : Data, n₀ ≤ d.n → Regime S ρ ζ d →
        ∃ F, Rare ρ K d P F ∧ ∀ o ∈ bulk d.n d.T ρ, ∀ ω, (o,ω) ∉ F →
          good (N ω) → (trial d (N ω) o).Quiet →
          Most ρ d.n e fun j => Window S (cap b d.n) (radius j) Z w h (trial d (N ω) o) := by
  obtain ⟨Z,K,hZ,hK,hu⟩ := hl 1 e 20 le_rfl he (by norm_num)
  obtain ⟨_,_,hv⟩ := hu 1 le_rfl
  obtain ⟨m,hm⟩ := eventually_atTop.mp (prepared hs hb hρ hz)
  refine ⟨Z+1,K,by linarith,hK,fun w hw => ?_⟩
  obtain ⟨δ,t,hδ,ht,hr⟩ := hv (w/2) (half_pos hw)
  refine ⟨δ,hδ,fun h _ hh => ⟨max t m,ht.trans (le_max_left _ _),?_⟩⟩
  intro Ω _ P _ N hN d hn hd
  obtain ⟨F,hF,hf,hg⟩ := hr Ω P N hN d ((le_max_left _ _).trans hn)
  refine ⟨F ∩ (bulk d.n d.T ρ ×ˢ univ),⟨hF.inter ((bulk_meas _ _ _).prod MeasurableSet.univ),
    inter_subset_right,fun o _ => (measureReal_mono (s₁ := {ω | (o,ω) ∈ F ∩ (bulk d.n d.T ρ ×ˢ univ)})
      (fun _ hx => hx.1)).trans (hf o)⟩,?_⟩
  intro o ho ω hω _ hq
  have h' := hg o ω (fun h => hω ⟨h,ho,mem_univ _⟩)
  apply h'.2.mono
  intro j hj hu'
  obtain ⟨_,hW,hcap,_,_,hready⟩ := hm _ ((le_max_right _ _).trans hn) d rfl hd o ho j hj
  have hsplit := (hu' (hready o.1 (by simp))).1 hq
  refine window_of_motion (by linarith) (by linarith) hcap ?_
  intro opt hop J p i q v hrun hnear hcut a ha ha'
  obtain ⟨h₁,h₂⟩ := hsplit opt hop J p i q v hrun hnear hcut a ha ha'
  exact ⟨h₁,fun ht => h₂ (ht.trans (mul_le_mul_of_nonneg_right hh (Variables.radius_pos j).le))⟩

end TetrominoDeposition.Sh.Refill
