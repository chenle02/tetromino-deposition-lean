/-
Le Chen. T:sh-order, I13 R1. L:sh-i13. The empty assignment of IV.2 supplies simultaneous
control on the translated first axis. Choose the range and tail constant before w. The filter
comparison follows Sh.PositiveCuts.Actual. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPositiveCutsProofMotion
public import TetrominoDeposition.Sh.UprightPositiveCutsProofSample

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Refill.First

open Graphical (Time Counts Clocks good)
open Shells Cuts
open Shells.Variables (Scales radius)
open Exchange (Cut cuts bulk sixOptions)
open Anchor (pre post)
universe u v
variable {S : Scales} {g : ℝ → ℝ} {ρ ζ b e : ℝ}

lemma most_mono {n : ℝ} {F G : ℕ → Prop} (h : Most ρ n e F)
    (imp : ∀ j ∈ scales ρ n, F j → G j) : Most ρ n e G := by
  refine ⟨h.1,le_trans ?_ h.2⟩
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1,fun hf => hj.2 (imp j hj.1 hf)⟩

set_option maxHeartbeats 800000 in
lemma actual (paths : UprightPaths.{u}) (hs : S.Physical g) (hρ : ρ ∈ Ioo 0 (1/2)) (hb : 0 < b)
    (hz : ζ ≤ 1) (hl : Swaps.Estimates.{u} S (g 0)) (he : 0 < e) :
    ∃ Z K : ℝ, 1 ≤ Z ∧ 0 < K ∧
    ∀ w : ℝ, 0 < w → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
    ∃ n₀ : ℝ, 1 ≤ n₀ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ d : Data, n₀ ≤ d.n → Regime S ρ ζ d →
        ∃ F, Rare ρ K d P F ∧ ∀ o ∈ bulk d.n d.H ρ, ∀ ω, (o,ω) ∉ F →
          good (N ω) → (d.atCut (N ω) o).Quiet →
          Most ρ d.n e fun j => Window S (cap b d.n) (radius j) Z w h (system d (N ω) o) := by
  obtain ⟨θ,hθ,hest⟩ := hl (1-ρ/2) (1-ρ/4) 6 (by linarith [hρ.2]) (by linarith [hρ.1])
    (by linarith [hρ.1])
  obtain ⟨U,G,hlaw,hpaths⟩ := hest θ hθ le_rfl
  obtain ⟨Ω₀,_,P₀,_,N₀,B₀,h₀⟩ := Cell.bits_exist.{0} 1
  obtain ⟨μ,hμ,hm,_⟩ := Cell.Chord.build_model h₀
  obtain ⟨hfreq,hgood⟩ := Films.tests hm hlaw
  obtain ⟨Z,K,hZ,hK,hcost⟩ := hfreq e 20 he (by norm_num)
  obtain ⟨C,k,hC,htest⟩ := hpaths Z 8 1 hZ (by norm_num) zero_lt_one
  let A := C * (1+1+1)^k
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by norm_num))
  refine ⟨A,K,hA,hK,?_⟩
  intro w hw
  obtain ⟨δ,hδ,hctl,_⟩ := htest 1 1 le_rfl le_rfl (w/2) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro h _ hh
  obtain ⟨n₀,hlim⟩ := eventually_atTop.mp (hcost.and (hctl.and
    ((prepared hs hb hρ hz).and (scales_large hρ))))
  refine ⟨max 1 n₀,le_max_left _ _,?_⟩
  intro Ω _ P _ N hc d hn hd
  obtain ⟨hE,hpath,hready,hne⟩ := hlim d.n ((le_max_right _ _).trans hn)
  obtain ⟨hB,hB'⟩ := hE Z le_rfl 1 le_rfl
  obtain ⟨F,hF,hout⟩ := Films.sample (ρ := ρ) hm hc d hB hB' hgood
  refine ⟨F,hF,?_⟩
  intro o ho ω hω _ hq
  obtain ⟨z,hz₁,hz₂,hread⟩ := hout o ho ω hω hq
  have hmost : Most ρ d.n e (fun j => z ∈ Variables.good U θ Z 1 j) :=
    ⟨hne,le_of_not_gt hz₂⟩
  refine most_mono hmost ?_
  intro j hj hgj
  obtain ⟨h₁,h₂⟩ := (Variables.mem_indices (d := 1-ρ/2) (e := 1-ρ/4)
    (by linarith [hρ.2]) (by linarith [hρ.1]) hd.1.1 j).mp hj
  apply window_of_motion (v := g 0) paths (admissible hq) hread
    (hready d rfl hd o ho j hj) hh
  intro opt
  exact (hpath 1 le_rfl j h₁ h₂ z hz₁ hgj [] (by simp) true opt).2.2

end TetrominoDeposition.Sh.Upright.Refill.First
