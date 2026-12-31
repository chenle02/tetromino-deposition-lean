/-
Le Chen. T:sh-order, I10b. P:sh-bar-count II. Book, Chapter 20. Choose both powers and
one threshold after the strict drop. Uses Cell.PhysicalScaleDrop.upper_power_ratio_of_drop.
-/
module

public import TetrominoDeposition.Sh.UprightRatiosTarget
public import TetrominoDeposition.Cell.PhysicalScaleDropUpper

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Ratios

open Graphical
open Shells Shells.Variables
open Cell (Bits)

universe u
variable {S : Scales} {g B : ℝ → ℝ}

/-- Both the lower power and the comparisons of the two moments keep
their threshold when the base time is increased. -/
theorem choose_scale (hB : Cell.PhysicalScaleProps g B) (hs : Preliminary.{u} B)
    (hd : Cell.StrictDrop B) (T : ℝ) :
    ∃ S : Scales, S.B = B ∧ T ≤ S.t₀ ∧ S.Physical g ∧ S.a ≤ 1/4 ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts), Clocks P N → ∀ t : Time, S.t₀ ≤ (t : ℝ) →
            MemLp (field N t 0 0) 2 P ∧
            c * S.B t ≤ √(variance (field N t 0 0) P) ∧
            √(variance (field N t 0 0) P) ≤ C * S.B t := by
  obtain ⟨a,c,C,t₀,ha,hc,hC,ht₀,hl,hm⟩ := hs
  obtain ⟨J,hJ,θ,hθ,hθ₁,t₁,hstep⟩ := hd
  obtain ⟨b,U,t₂,hb,hb',hU,_,hu⟩ :=
    Cell.PhysicalScaleDrop.upper_power_ratio_of_drop
      (u := fun s : ℝ => B s ^ 2 / s) (fun s => rfl) hB.1
      (Cell.PhysicalScaleDrop.u_antitone_of_sqrt_ratio hB.1 hB.2.2.2.2.2)
      hJ hθ hθ₁ hstep
  let r := max t₀ (max T t₂)
  let R := max (1/c) U
  have hr : t₀ ≤ r := le_max_left _ _
  have hR : 1 ≤ R := hU.trans (le_max_right _ _)
  have hR' : 0 < R := one_pos.trans_le hR
  have hRc : 1 ≤ c * R := (div_le_iff₀' hc).mp (le_max_left _ _)
  refine ⟨⟨B,r,min a (b/2),b,R⟩,rfl,(le_max_left _ _).trans (le_max_right _ _),
    ⟨ht₀.trans hr,lt_min ha (half_pos hb),(min_le_right _ _).trans_lt (half_lt_self hb),
      hb',hR,hB.1,hB.2.2.2.2.1,hB.2.2.1,hB.2.1,?_⟩,
    (min_le_right _ _).trans (by linarith only [hb']),c,C,hc,hC,?_⟩
  · intro s t hst ht
    change r ≤ s at hst
    have hs' := hr.trans hst
    have hs₀ : 0 < s := one_pos.trans_le (ht₀.trans hs')
    have H : 1 ≤ t/s := (one_le_div hs₀).mpr ht
    have ht' : t₂ ≤ s := (le_max_right _ _).trans ((le_max_right _ _).trans hst)
    refine ⟨?_,(hu s t ht' ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (zero_le_one.trans H) _)),hB.2.2.2.2.2 s t hs₀ ht⟩
    change (t/s)^min a (b/2) / R ≤ B t / B s
    refine le_trans ?_ (hl s t hs' ht)
    rw [div_le_iff₀ hR']
    calc
      _ ≤ (t/s)^a := Real.rpow_le_rpow_of_exponent_le H (min_le_left _ _)
      _ ≤ (t/s)^a * (c * R) := le_mul_of_one_le_right
        (Real.rpow_nonneg (zero_le_one.trans H) _) hRc
      _ = _ := by ring
  · intro Ω _ P _ N hN t ht
    obtain ⟨hf,-,-,hlo,hhi⟩ := hm Ω P N hN t (hr.trans ht)
    exact ⟨hf,hlo,hhi⟩

end TetrominoDeposition.Sh.Upright.Ratios
