/-
Le Chen. Uniform halving along a single sequence of record horizons. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapBuildRow
public import TetrominoDeposition.Ages.GapHits
public import TetrominoDeposition.Ages.GapPower

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ages.Diagram.GapSetup

open Graphical

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ}

lemma hit_power (G : X.GapSetup ν cap) {c t₀ : ℝ} (hc : 0 < c) (ht : 1 ≤ t₀)
    (hg : X.InitialGrowth c t₀) (h : ∀ _ : X.GapRow ν cap, False) :
    ∃ ξ q d D : ℝ, 0 < ξ ∧ 1 < q ∧ 0 < d ∧ 0 < D ∧ X.SpeedGap cap ξ q d D := by
  let R := max 2 (G.L*G.A+1)
  have hR : 2 ≤ R := le_max_left _ _
  have hr : G.L*G.A < R := (lt_add_one _).trans_le (le_max_right _ _)
  obtain ⟨M,hM,hits⟩ := gap_hits.{v} G.hC hc ht G.hL G.hA (one_lt_two.trans_le hR)
    hr G.a G.c cap G.ζ G.b G.ha
  obtain ⟨T,hT⟩ := hits G.scores hg G.ratios G.hζ
  have hl : X.HitList cap T := by
    refine ⟨fun i => (hT i).1,fun i => (hT i).2.2.2.1,?_,antitone_nat_of_succ_le ?_⟩
    · intro i
      exact (mul_le_mul_of_nonneg_right hR (G.B_pos (hT i).1).le).trans (hT i).2.2.2.2.1
    · intro i
      have hi := (hT i).1
      have hs := (hT i).2.2.1
      have hle := (le_mul_of_one_le_left (zero_le_one.trans hi) G.hA.le).trans hs
      exact (G.ratios (T i) hi (T (i+1)) hle).2.2.2.2.2
        ((le_div_iff₀ (zero_lt_one.trans_le hi)).mpr hs)
  have halve : ∃ N : ℕ, 1 ≤ N ∧ ∀ i : ℕ,
      X.slope 0 (1/8) cap (T (i+N)) ≤ X.slope 0 (1/8) cap (T i)/2 := by
    by_contra! hlong
    exact (gap_build_row G hl hlong).elim h
  obtain ⟨N,hN,hhalf⟩ := halve
  obtain ⟨ξ,q,d,D,hξ,hq,hd,hD,hpow⟩ := gap_power.{v} G.hA G.hL G.hcap hM hN
    G.a G.c G.C G.γ G.M G.ζ G.b G.ha
  exact ⟨ξ,q,d,D,hξ,hq,hd,hD,hpow G.scores G.speed G.ratios T
    (fun i => ⟨(hT i).1,(hT i).2.1,(hT i).2.2.1⟩) hhalf⟩

end TetrominoDeposition.Ages.Diagram.GapSetup
