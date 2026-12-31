/-
Le Chen. The common-site exceptional set is controlled by two events. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.RallyRate
public import TetrominoDeposition.Shells.Selected.RallyTogether

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter

namespace Rally

variable {Ω : Type*} [MeasurableSpace Ω] {R : Measure Ω} [IsProbabilityMeasure R]
  {f : Ω → AxisZ} {G : ℤ → AxisZ → ℝ} {T A B C K e D c h b : ℝ}
  {m : ℕ} {site : Fin m → ℤ}

lemma failure (hf : Measurable f)
    (hs : ∀ᵐ ω ∂R, RegularAxis (f ω) ∧ FiniteSearch (f ω))
    (hl : ∀ X, RegularAxis X → Cutting X ∧ Planarity X)
    (he : ∀ᵐ ω ∂R, Choices T (f ω))
    (hg : ∀ᵐ ω ∂R, ∀ x, Greatest (slab 0 T (f ω)) x (G x (f ω)))
    (ho : Oscillation (R.map f) G C)
    (hC : 1 ≤ C) (hK : 1 ≤ K) (hD : 0 < D)
    (hT : 1 ≤ T) (hA : 1 ≤ A) (hB : 0 < B)
    (hh : h ≤ 0.02*T) (hb : 0 ≤ b) (hbudget : b + 2*(B/4) ≤ B)
    (hr : T^e*A ≤ B*K)
    (hm : 0 < m) (hsite : ListsBand (A^2) site)
    (hu : R.real {ω | ¬ MeetsOften T h B site (fun _ => 0) (f ω)} ≤ D*T^(-c)) :
    R.real {ω | ¬ Together T (A^2) b (f ω)} ≤ (D+8*C*K)*T^(-min c e) := by
  have h₀ := zero_lt_one.trans_le hT
  have hx := rate h₀ hB hC hr (oscillation hf ho hC hA hB)
  refine (Cell.real_event_le ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add hu hx).trans (rate_add hT hD hC hK)))
  filter_upwards [hs,he,hg] with ω hw he' hg'
  intro hbad
  by_cases hm' : MeetsOften T h B site (fun _ => 0) (f ω)
  · refine Or.inr ?_
    intro hz
    obtain ⟨hcut,hplan⟩ := hl _ hw.1
    exact hbad (together hcut hplan he' h₀ hh hb hbudget
      (G := fun x => G x (f ω)) hg' hz hm hsite hm')
  · exact Or.inl hm'

end Rally

end TetrominoDeposition.Shells.Selected
