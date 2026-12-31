/-
Le Chen. T:sh-order, I10b. P:sh-bar-count II. Book, Chapter 20. Confinement to the strip
through all cuts at one selected age. Adapted from Cell.PhysicalConfinement modules Selection
and PhysicalConfinementTarget.
-/
module

public import TetrominoDeposition.Sh.UprightRatiosProofMesh

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Ratios

open Graphical
open Shells Shells.Variables
open Cell (Bits)

namespace Strip

open Cell Endgame Function Cell.PhysicalConfinement Cell.PhysicalScaleRatio Cell.PhysicalExcess
open scoped ENNReal

theorem confinement.{u} {v B : ℝ → ℝ} (data : Data.{u} v B) (hno : ¬ StrictDrop B) :
    ∀ ζ L e ε T : ℝ, 0 < ζ → ζ < 1 / 8 → 0 < L → 0 < e → 0 < ε →
      ∃ t : Time, max 1 T ≤ (t : ℝ) ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts), Clocks P N →
          ∀ (w : Time) (z : ℝ), ∃ E : Set Ω, MeasurableSet E ∧ P.real E ≤ ε ∧
            ∀ ω ∉ E, ∀ (x y q : ℤ) (cs : List ℤ),
              Route (N ω) Upright.M w y (Ioc w (w + t)) cs x q →
              let b := B (t : ℝ)
              |(y : ℝ) - z| ≤ ζ * b ^ 2 →
              -L ≤ ((q : ℝ) - (t : ℝ) * v 0) / b →
              1 - ζ / 4 ≤ ((x : ℝ) - y) / b ^ 2 →
              inPhysicalStrip (N ω) Upright.M w t z b ζ cs x y q ∧
                ((x : ℝ) - y) / b ^ 2 ≤ 1 + e := by
  intro ζ L e ε T hζ hζ' hL he hε
  have hB := data.scale
  obtain ⟨γ,c,C,t₀,hg,hc,_,_,hZ⟩ := control_budget data
  obtain ⟨A,hA,hp⟩ := small_tail (C := C) hc (show 0 < ε/4 by positivity)
  have hA₀ := zero_lt_one.trans_le hA
  obtain ⟨d,hz,hsmall⟩ := small_mesh (A := A) (L := L) (c := c) hg hζ
  let m : ℕ := 4^d
  have hcast : (m:ℝ) = 4^d := by simp [m]
  have hm : 1 ≤ m := one_le_pow₀ (by decide : 1 ≤ (4:ℕ))
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ := zero_lt_one.trans_le hm'
  rw [← hcast] at hz hsmall
  let D := 1 + (A+L)/c
  have hD : 0 < D := by unfold D; positivity
  let δ := ε/4 / (m:ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδm : (m:ℝ)*δ = ε/4 := by unfold δ; field_simp
  have hδε : δ ≤ ε/4 := by rw [← hδm]; exact le_mul_of_one_le_left hδ.le hm'
  let G := (gridCount (m*D) 4:ℝ)
  obtain ⟨A',hA',hp'⟩ := small_tail (C := G*C) hc hδ
  rw [mul_assoc] at hp'
  have hA₀' := zero_lt_one.trans_le hA'
  obtain ⟨t,s,hs,ht,hw,hw',hprob⟩ := Excess.ages data hno d
    (m*(L+A')) (m*D) (min e (ζ/8)) δ (ζ/16) (max t₀ T)
    (by positivity) (by positivity) (lt_min he (by positivity)) hδ
    (by positivity) (by linarith)
  rw [← hcast] at ht hw hw'
  have hs₁ := (le_max_left _ _).trans hs
  have hs₀ := zero_lt_one.trans_le hs₁
  obtain ⟨hsZ,hsT⟩ := max_le_iff.mp ((le_max_right _ _).trans hs)
  have hst : (s:ℝ) ≤ t := by rw [ht]; exact le_mul_of_one_le_left hs₀.le hm'
  have hu := hB.1 _ hs₀
  have hb := hB.1 _ (hs₀.trans_le hst)
  refine ⟨t,(max_le hs₁ hsT).trans hst,?_⟩
  intro Ω _ P _ N hmks w z
  have whole := hZ hmks A z w t hA (hsZ.trans hst)
  have full := speed_budget (hprob Ω P N hmks t (Or.inl rfl) w z).2
  have upper := budget_range (m := m) (ε := δ) fun i _ =>
    (upper_budget (D := m*D) (z := z) hu
      (fun r => hZ hmks A' r (gridTime w s i) s hA' hsZ)).mono hp' (fun _ => id)
  have pieces := budget_range (m := m) fun i _ =>
    speed_budget (hprob Ω P N hmks s (Or.inr rfl) (gridTime w s i) z).2
  have total := (whole.both full).both (upper.both pieces)
  apply Budget.cover (p := fun ω => Confined (N ω) w t z (v 0) (B t) ζ L e)
  refine total.mono (by linarith only [hp,hδm,hδε]) ?_
  exact fun ω h => deterministic hm hs₁ ht hb hu hg hc hL hA₀ hA₀' rfl hζ hζ'
    hz hsmall hw hw' h.1.1 h.1.2 h.2.1 h.2.2

end Strip

end TetrominoDeposition.Sh.Upright.Ratios
