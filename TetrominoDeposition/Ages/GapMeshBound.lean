/-
Le Chen. Use the dyadic Jensen estimate on finitely many adjacent pairs. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapMeshGrid
public import TetrominoDeposition.Ages.GapJensen
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical

universe v

lemma mesh_grid_bound {C Q ε : ℝ} {J : ℕ}
    (hC : 0 < C) (hQ : (2:ℝ)^J ≤ Q) (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
      {ν : Measure (Profile ℝ)} {n : ℕ} {b W : ℝ},
      X.FlatLimit ν → X.Invariant ν → 0 < b → J ≤ n → (2:ℝ)^(n-J) ≤ W →
      gapEnergy ν b (n-J) ≤ 4*C+2 → gapEnergy ν b (n-J) - gapEnergy ν b (n+1) ≤ d →
      ∀ q : ℤ, |(q:ℝ)| ≤ Q → let j := q*2^(n-J)
        ν.real {P | ε/2*(W*b) < |P j - gapSlope b n P * (j:ℝ) * b|} ≤ ε/2 := by
  let F : Finset ℤ := Finset.Icc ⌈-Q⌉ ⌊Q⌋
  have hQ₀ : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  let η := min ((ε/2)/(2*Q^2)) ((ε/2)/((F.card:ℝ)+1))
  have hη : 0 < η := by unfold η; positivity
  have hm : 2*Q^2*η ≤ ε/2 := (le_div_iff₀' (by positivity)).mp (min_le_left _ _)
  have hf : (F.card:ℝ)*η ≤ ε/2 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le).trans
      ((le_div_iff₀' (by positivity)).mp (min_le_right _ _))
  obtain ⟨d,hd,ht⟩ := gap_jensen.{v} (by positivity : 0 < 4*C+2) hη
  refine ⟨d,hd,?_⟩
  intro Ω _ X ν n b W hl hv hb hJ hW hg hp q hq j
  let _ := hl.1
  let E (k : ℤ) := {P | η < |gapIncrement b (n-J) (k*2^(n-J)) P -
    gapIncrement b (n-J) (k*2^(n-J)+2^(n-J)) P|}
  have ha := gap_energy_anti hl hv b (Nat.add_le_add_right (Nat.sub_le n J) 1)
  have hs (k : ℤ) : ν.real (E k) ≤ η :=
    ht hl hv hb hg ((sub_le_sub le_rfl ha).trans hp) (k*2^(n-J))
  refine le_trans ?_ ((measureReal_biUnion_finset_le (μ := ν) F E).trans ?_)
  · apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hl.2.1] with P hP hn
    by_contra hu
    apply not_lt_of_ge (mesh_grid hJ hb hη hm hQ hW hP ?_ q hq) hn
    intro k hk
    have hf' : k ∈ F := by
      rw [Finset.mem_Icc,Int.ceil_le,Int.le_floor]
      exact abs_le.mp hk
    exact le_of_not_gt fun hk' => hu (mem_iUnion₂.mpr ⟨k,hf',hk'⟩)
  · refine (Finset.sum_le_sum fun k _ => hs k).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact hf

end TetrominoDeposition.Ages.Diagram
