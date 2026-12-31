/-
Le Chen. The tests at all levels above a given test, with displacement
tests. The displacement test at the radius of the level J belongs to the failures of the level
J+1. So if no test above the level J fails, then no path that starts in or next to the box J
moves far down to an age r inside the box. Book, Chapter 19, L:mix-count with E:mix-22.
-/
module

public import TetrominoDeposition.Mix.FailedAssembly
public import TetrominoDeposition.Mix.MeshTests

@[expose] public section
noncomputable section

open MeasureTheory Function Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time good)
open Ages (Diagram)
open Cell (ClockField clocksOf)
open Cell.SpatialTest Cell.BoxRedraw Cell.Competition

/-- The levels with displacement tests: `LevelBody` for the bounds of a box, and the displacement
from the box down to an age r, if no test above the level fails. -/
def CalmBody.{v} (om C c Dl : ℝ) : Prop :=
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (i : ℤ) (r b : Time) (L : ℕ)
      (F₀ : Set ClockField), IsLocal (strip (slabSites i (levelRad L 0 : Time))
        (X.physical (b - levelRad L 0 : Time)) (X.physical b)) F₀ →
      ∃ Φ D : ℕ → Set ClockField, Φ 0 = F₀ ∧
        (∀ J, IsLocal (strip (slabSites i (levelRad L J : Time))
          (X.physical (b - levelRad L J : Time)) (X.physical b)) (Φ J)) ∧
        (∀ J, MeasurableSet (D J)) ∧
        (∀ J, X.law {ω | clocksOf X.N X.B ω ∈ Φ (J+1)} ≤ ENNReal.ofReal
          (C * Real.exp (-(c * (2:ℝ) ^ (((L + 9 * (J+1) : ℕ) : ℝ) * (1 - om)))))) ∧
        (∀ J, ∀ᵐ ω ∂X.law, (∀ J', J < J' → clocksOf X.N X.B ω ∉ Φ J') →
          redrawChance X.law X.N X.B (slabSites i (levelRad L J : Time))
            (X.physical (b - levelRad L J : Time)) (X.physical b) (D J)
            (clocksOf X.N X.B ω) ≤ 1/2) ∧
        (∀ J, ∀ᵐ w ∂(X.law.prod X.law),
          let x := clocksOf X.N X.B w.1
          let x' := boxRedraw X (slabSites i (levelRad L J : Time)) (b - levelRad L J) b x
            (clocksOf X.N X.B w.2)
          (∀ J', J < J' → x ∉ Φ J') → x' ∉ D J → ∃ (A : Time) (K G : ℝ), 0 ≤ G ∧
            2 * (2*K + G) ≤ Dl * (levelRad L J : Time) ∧
            BoxPair X.d (fieldE X x) (fieldE X x') (fieldS X x) (fieldS X x') A
              (b - levelRad L J) b i (levelRad L J : Time) K G) ∧
        ∀ J, ∀ᵐ ω ∂X.law, (∀ J', J < J' → clocksOf X.N X.B ω ∉ Φ J') → r ≤ b →
          (b:ℝ) - r ≤ 2 * (levelRad L J : Time) →
          RedrawTest (levelRad L J : Time) r b (sitesIn i ((levelRad L J : Time) + 1))
            (eClocks X ω) (sNoise X ω)

universe v

lemma levelRad_next (L J : ℕ) :
    ((levelRad L (J+1) : Time) : ℝ) = 512 * (levelRad L J : Time) := by
  rw [levelRad_coe, levelRad_coe, show L + 9*(J+1) = 9 + (L + 9*J) by ring, pow_add]
  norm_num

/-- The displacement test at one level: a local failure of the next level. -/
lemma calm_event {S : Type v} [MeasurableSpace S] (X : Diagram S) {om : ℝ} (h0 : 0 < om)
    (i : ℤ) (r b : Time) (L J : ℕ) : ∃ V : Set ClockField,
      IsLocal (strip (slabSites i (levelRad L (J+1) : Time))
        (X.physical (b - levelRad L (J+1) : Time)) (X.physical b)) V ∧
      X.law {ω | clocksOf X.N X.B ω ∈ V} ≤ ENNReal.ofReal
        (15 * Real.exp (-(1/256 * (2:ℝ) ^ (((L + 9*(J+1) : ℕ) : ℝ) * (1 - om))))) ∧
      ∀ᵐ ω ∂X.law, clocksOf X.N X.B ω ∉ V → r ≤ b →
        (b:ℝ) - r ≤ 2 * (levelRad L J : Time) →
        RedrawTest (levelRad L J : Time) r b (sitesIn i ((levelRad L J : Time) + 1))
          (eClocks X ω) (sNoise X ω) := by
  set R : Time := levelRad L J with hR
  have hR1 : (1:ℝ) ≤ R := levelRad_one L J
  have hR9 := levelRad_next L J
  rw [← hR] at hR9
  by_cases hc : r ≤ b ∧ (b:ℝ) - r ≤ 2 * R
  · obtain ⟨F,f1,f2,f3⟩ := redraw_event (Y := sitesIn i ((R:ℝ) + 1))
      (Bridge.noise_law X).toStickyNoise hR1 hc.1 hc.2
    have loc := box_local X (nearSites R (sitesIn i ((R:ℝ) + 1))) hc.1
    refine ⟨boxTest X (nearSites R (sitesIn i ((R:ℝ) + 1))) r b F,?_,?_,?_⟩
    · refine (boxTest_local X f1).mono (strip_grow X ?_ ?_ le_rfl)
      · rintro z ⟨v,hv,hz⟩
        have g1 := mem_sitesIn.1 hv
        have g2 := abs_sub_le (z:ℝ) v i
        change |(z:ℝ) - i| ≤ (levelRad L (J+1) : Time)
        rw [hR9]
        linarith
      · rw [tsub_le_iff_right, ← NNReal.coe_le_coe, NNReal.coe_add, hR9]
        linarith [hc.2]
    · have card : ((sitesIn i ((R:ℝ) + 1)).card : ℝ) ≤ 5 * R := by
        have := card_sitesIn i (ρ := (R:ℝ) + 1) (by linarith)
        linarith
      have y1 : (2:ℝ) ^ (((L + 9*(J+1) : ℕ) : ℝ) * (1 - om)) ≤ 512 * R := by
        rw [← hR9, levelRad_coe, ← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have : (0:ℝ) ≤ ((L + 9*(J+1) : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
      rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)]
      change X.law.real _ ≤ _
      refine (le_of_eq (measureReal_congr ?_)).trans (f3.trans ?_)
      · filter_upwards [loc] with ω g
        exact g F
      · have e1 : (R:ℝ) ≤ Real.exp R := by linarith [Real.add_one_le_exp (R:ℝ)]
        calc 3 * ((sitesIn i ((R:ℝ) + 1)).card : ℝ) * Real.exp (-3 * R)
            ≤ 3 * (5 * R) * Real.exp (-3 * R) := by gcongr
          _ ≤ 3 * (5 * Real.exp R) * Real.exp (-3 * R) := by gcongr
          _ = 15 * Real.exp (-(2 * R)) := by
              rw [show 3 * (5 * Real.exp R) * Real.exp (-3 * R) =
                15 * (Real.exp R * Real.exp (-3 * R)) by ring, ← Real.exp_add]
              ring_nf
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
              linarith
    · filter_upwards [f2, loc] with ω g1 g2 g3 _ _
      by_contra hno
      exact g3 ((g2 F).2 (g1 hno))
  · refine ⟨∅,⟨∅,MeasurableSet.empty,by simp⟩,?_,ae_of_all _ fun ω _ a1 a2 =>
      (hc ⟨a1,a2⟩).elim⟩
    simp

/-- **The levels with displacement tests.** -/
theorem calm_levels (hL : LevelTests.{v}) {om : ℝ} (h0 : 0 < om) (h1 : om < 1) :
    ∃ C c Dl : ℝ, 1 ≤ C ∧ 0 < c ∧ 1 ≤ Dl ∧ CalmBody.{v} om C c Dl := by
  obtain ⟨C,c,Dl,hC,hc,hD,body⟩ := hL om h0 h1
  refine ⟨C+15,min c (1/256),Dl,by linarith,lt_min hc (by norm_num),hD,
    fun S _ X i r b L F₀ hF₀ => ?_⟩
  obtain ⟨Φ,D,e0,loc,mD,price,half,pair⟩ := body S X i b L F₀ hF₀
  choose V vl vp vc using fun J => calm_event X h0 i r b L J
  let Ψ : ℕ → Set ClockField := fun J => Nat.casesOn J F₀ fun J => Φ (J+1) ∪ V J
  have up : ∀ (x : ClockField) (J : ℕ), (∀ J', J < J' → x ∉ Ψ J') →
      (∀ J', J < J' → x ∉ Φ J') ∧ x ∉ V J := by
    intro x J hx
    refine ⟨fun J' hJ' hb => ?_,fun hb => hx (J+1) (Nat.lt_succ_self J) (Or.inr hb)⟩
    obtain ⟨K,rfl⟩ : ∃ K, J' = K+1 := ⟨J'-1,by omega⟩
    exact hx (K+1) hJ' (Or.inl hb)
  refine ⟨Ψ,D,rfl,fun J => ?_,mD,fun J => ?_,fun J => ?_,fun J => ?_,fun J => ?_⟩
  · cases J with
    | zero => exact hF₀
    | succ J => exact (loc (J+1)).union (vl J)
  · set y := (2:ℝ) ^ (((L + 9 * (J+1) : ℕ) : ℝ) * (1 - om)) with hy
    have hy0 : 0 ≤ y := by positivity
    calc X.law {ω | clocksOf X.N X.B ω ∈ Ψ (J+1)}
        ≤ X.law {ω | clocksOf X.N X.B ω ∈ Φ (J+1)} + X.law {ω | clocksOf X.N X.B ω ∈ V J} :=
          measure_union_le {ω | clocksOf X.N X.B ω ∈ Φ (J+1)} {ω | clocksOf X.N X.B ω ∈ V J}
      _ ≤ _ := add_le_add (price J) (vp J)
      _ = ENNReal.ofReal (C * Real.exp (-(c * y)) + 15 * Real.exp (-(1/256 * y))) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [add_mul]
          refine add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
            (mul_le_mul_of_nonneg_right (min_le_left _ _) hy0))) (by linarith))
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
              (mul_le_mul_of_nonneg_right (min_le_right _ _) hy0))) (by norm_num))
  · filter_upwards [half J] with ω h hx
    exact h (up _ J hx).1
  · filter_upwards [pair J] with w h x x' hx hn
    exact (h (up _ J hx).1).2 hn
  · filter_upwards [vc J] with ω h hx
    exact h (up _ J hx).2

end TetrominoDeposition.Mix
