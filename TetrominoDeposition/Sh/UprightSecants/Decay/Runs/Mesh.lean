/- Le Chen. I4b, following SQ1 Q5d (b). Linear approximation for the pinned law. Adapted
from Ages/GapMesh. Adapted from Sh/Decay/Runs/Mesh.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightSecants.Decay.Runs.Grid
public import TetrominoDeposition.Sh.UprightSecants.Decay.Runs.Round
public import TetrominoDeposition.Ages.GapMeshMatch
public import TetrominoDeposition.Ages.GapMeshGeometry

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightSecants.Decay.Dyadic

open Graphical Ages.Diagram

/-- The constants are fixed before choosing the width, the profile law, or the tested site. -/
lemma gap_mesh {C A ε : ℝ} (hC : 0 < C) (hA : 1 ≤ A) (he : 0 < ε) :
    ∃ J : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ {ν : Measure (Profile ℝ)} {n : ℕ} {b h W : ℝ},
      Pinned ν → 0 < b → b ≤ h → h ≤ 2*b →
      (2:ℝ)^n ≤ W → W < 2*(2:ℝ)^n → J ≤ n →
      (∀ i : ℤ, (∫ P, |P i| ∂ν) ≤ C*b*(δ*W+|(i:ℝ)|)) →
      gapEnergy ν b (n-J) ≤ 4*C+2 → gapEnergy ν b (n-J) - gapEnergy ν b (n+1) ≤ δ →
      ∀ i : ℤ, |(i:ℝ)| ≤ A*W →
        ν.real {P | ε*(W*h) < |P i - gapSlope h n P * i * h|} ≤ ε := by
  let ρ := (ε/2)^2/(6*C+2)
  have hr : 0 < ρ := by unfold ρ; positivity
  have hρ : (6*C+2)*ρ = (ε/2)^2 := mul_div_cancel₀ _ (by positivity)
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt (1/ρ) (show (1:ℝ) < 2 from one_lt_two)
  have hm : 1 ≤ ρ*(2:ℝ)^J := ((div_lt_iff₀' hr).mp hJ).le
  have hQ : (2:ℝ)^J ≤ 2*A*(2:ℝ)^J+1 := by
    have h₁ := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ (2:ℝ)^J)
    linarith only [h₁,show 0 < (2:ℝ)^J by positivity]
  obtain ⟨d,hd,hd'⟩ := mesh_grid_bound hC hQ he
  refine ⟨J,min ρ d,lt_min hr hd,?_⟩
  intro ν n b h W hν hb hh _ hw hw' hj h₁ hg hdrop i hi
  have := hν.prob
  have hW : 0 < W := lt_of_lt_of_le (by positivity) hw
  obtain ⟨q,hq,hit⟩ := mesh_site hj hw' hA i hi
  obtain ⟨hL,hL'⟩ := mesh_size hr hj hm hw
  have ha := hd' hν hb hj hL' hg (hdrop.trans (min_le_right _ _)) q hq
  have hen := (gap_energy_anti hν b (Nat.sub_le n J)).trans hg
  have hc := mesh_round hν hC hb hW he (min_le_left _ _) hρ hit hL h₁ hen
  refine (measureReal_mono ?_ (measure_ne_top ν _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add ha hc).trans_eq (add_halves ε)))
  intro P hP
  by_cases hn : ε/2*(W*b) < |P (q*2^(n-J)) - gapSlope b n P * ((q*2^(n-J):ℤ):ℝ) * b|
  · exact Or.inl hn
  apply Or.inr
  rw [Set.mem_ofPred_eq]
  refine le_of_not_gt fun ht => ?_
  exact not_lt_of_ge (mesh_match hb hh hW he hit (not_lt.mp hn) ht.le) hP

end TetrominoDeposition.Sh.UprightSecants.Decay.Dyadic
