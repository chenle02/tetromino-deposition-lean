/- Le Chen. R4. Nested tests. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Refill.Mesh
public import TetrominoDeposition.Sh.AnchorInteriorTarget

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

open AnchorTestCount

variable {S : Scales} {g : ℝ → ℝ} {ρ ζ t : ℝ} {d : Data}

def Room (S : Scales) (d : Data) (ρ t : ℝ) : Prop :=
  ∀ j ∈ scales ρ d.n, t ≤ radius j ∧ S.t₀ ≤ radius j ∧
    ∀ z ∈ mesh S d ρ (radius j), Active d (radius j) z

lemma mesh_room (hs : S.Physical g) (hρ : ρ ∈ Ioo 0 (1/2)) (hz : ζ ≤ ρ) (t : ℝ) :
    ∀ᶠ n : ℝ in atTop, ∀ d : Data, d.n = n → Regime S ρ ζ d → Room S d ρ t := by
  filter_upwards [prepared hs one_pos hρ (show ζ ≤ 1 by linarith [hρ.2]),
    (tendsto_rpow_atTop (show 0 < (1/2:ℝ) by norm_num)).eventually_ge_atTop (max t S.t₀)]
    with n h h' d he hd j hj
  have ht := max_le_iff.mp (h'.trans (he ▸ (radius_bounds hρ.1 hρ.2 hd.1.1 hj).2.2 :
      n^(1/2:ℝ) ≤ radius j))
  refine ⟨ht.1,ht.2,fun z hz' => ?_⟩
  obtain ⟨o,ho,rfl⟩ := (Finset.mem_filter.mp hz').2
  obtain ⟨hr,hw,_,ha,hb,_⟩ := h d he hd o ho j hj
  have hx := abs_le.mp (distances o hr hw).1
  exact ⟨by linarith [hx.2],by linarith [hx.1]⟩

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {D τ σ w : ℝ}

lemma interior_grid (hN : Clocks P N) (hr : Room S d ρ t)
    (h : ∀ r : ℝ, t ≤ r → ∀ (d : Data) (z : Cut), Active d r z →
      let Q := AnchorTestCount.box d S D r z
      ∃ F : Set Counts, MeasurableSet F ∧ (∀ n, good n → (n ∈ F ↔ AnchorCylinder.Fail Q n σ w)) ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts), Clocks P N →
          ∀ f, Measurable f → Off N (region Q) f →
            (∫⁻ ω, f ω * hit N F ω ∂P) ≤ ENNReal.ofReal τ * ∫⁻ ω, f ω ∂P) :
    ∃ F : ℕ → Cut → Set Counts, (∀ j z, MeasurableSet (F j z)) ∧
      ∀ j ∈ scales ρ d.n, ∀ z ∈ mesh S d ρ (radius j),
        let Q := AnchorTestCount.box d S D (radius j) z
        (∀ n, good n → (n ∈ F j z ↔ AnchorCylinder.Fail Q n σ w)) ∧
          ∀ f, Measurable f → Off N (region Q) f →
            (∫⁻ ω, f ω * hit N (F j z) ω ∂P) ≤ ENNReal.ofReal τ * ∫⁻ ω, f ω ∂P := by
  have hall : ∀ j z, ∃ F : Set Counts, MeasurableSet F ∧
      (j ∈ scales ρ d.n → z ∈ mesh S d ρ (radius j) →
        let Q := AnchorTestCount.box d S D (radius j) z
        (∀ n, good n → (n ∈ F ↔ AnchorCylinder.Fail Q n σ w)) ∧
          ∀ f, Measurable f → Off N (region Q) f →
            (∫⁻ ω, f ω * hit N F ω ∂P) ≤ ENNReal.ofReal τ * ∫⁻ ω, f ω ∂P) := by
    intro j z
    by_cases hh : j ∈ scales ρ d.n ∧ z ∈ mesh S d ρ (radius j)
    · obtain ⟨F,hF,he,hp⟩ := h _ (hr j hh.1).1 d z ((hr j hh.1).2.2 z hh.2)
      exact ⟨F,hF,fun _ _ => ⟨he,hp Ω P N hN⟩⟩
    · exact ⟨∅,MeasurableSet.empty,fun hj hz => (hh ⟨hj,hz⟩).elim⟩
  choose F hm hi using hall
  exact ⟨F,hm,fun j hj z hz => hi j z hj hz⟩

end TetrominoDeposition.Sh.Refill
