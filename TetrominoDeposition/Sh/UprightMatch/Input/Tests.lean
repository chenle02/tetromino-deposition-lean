/-
Le Chen. T:sh-order, I14c, the input of J2. Test 1 in the bar cost. Adapted from the
square (Sh/SquareMatch/Assembly/Tests.lean, path_bounds), itself after
Exchange/Radii/Paths.lean.
-/
module

public import TetrominoDeposition.Sh.UprightMatchedTarget

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.Upright.Matching.Build

open Shells Exchange Graphical
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies)
open Upright.Cuts (Data)

universe u

/-- The constants of P:tt-shells at time radius 8 and gap 1/16, for the constant Z of the
tests. They come before the tests Φ, the return time h before the size n. -/
theorem path_bounds {S : Scales} {v σ d e P : ℝ} {U : Readers} {good' : ℝ → Set Copies}
    (hp : Swaps.PathBounds S.B v U good' σ d e P) {Z : ℝ} (hZ : 1 ≤ Z) :
    ∃ E : Exchange.Match.Bounds, ∀ Φ : Finset (ℝ × ℝ × ℝ),
      (∀ φ ∈ Φ, 1 ≤ φ.1 ∧ 1 ≤ φ.2.1 ∧ 0 < φ.2.2) →
      ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h ≤ h₁ → ∀ᶠ n : ℝ in atTop,
        ∀ D, 1 ≤ D → ∀ j, n ^ d ≤ Variables.radius j → Variables.radius j ≤ n ^ e →
          ∀ z ∈ good' D, z ∈ Variables.good U σ Z D j → ∀ L : List ℕ, (∀ l ∈ L, l ≤ j) → ∀ i,
            Tested E Φ S v (Variables.radius j) h (n ^ P) (side i (assign S.B D L z)) := by
  classical
  obtain ⟨C, k, hC, H⟩ := hp Z 8 (1/16) hZ (by norm_num) (by norm_num)
  let ok (φ : ℝ × ℝ × ℝ) : Prop := 1 ≤ φ.1 ∧ 1 ≤ φ.2.1 ∧ 0 < φ.2.2
  let δ (K A η : ℝ) : ℝ := if g : ok (K,A,η) then (H K A g.1 g.2.1 η g.2.2).choose else 1
  have hδ (φ : ℝ × ℝ × ℝ) (g : ok φ) := (H φ.1 φ.2.1 g.1 g.2.1 φ.2.2 g.2.2).choose_spec
  have eδ (φ : ℝ × ℝ × ℝ) (g : ok φ) :
      δ φ.1 φ.2.1 φ.2.2 = (H φ.1 φ.2.1 g.1 g.2.1 φ.2.2 g.2.2).choose := dite_eq_left g
  refine ⟨⟨C, k, δ, hC, fun K A η h1 h2 h3 => ?_⟩, fun Φ hΦ => ?_⟩
  · rw [eδ (K,A,η) ⟨h1, h2, h3⟩]
    exact (hδ (K,A,η) ⟨h1, h2, h3⟩).1
  have hmin : ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ φ ∈ Φ, h₁ ≤ δ φ.1 φ.2.1 φ.2.2 := by
    have hpos : ∀ φ ∈ Φ, 0 < δ φ.1 φ.2.1 φ.2.2 := fun φ hφ => by
      rw [eδ φ (hΦ φ hφ)]; exact (hδ φ (hΦ φ hφ)).1
    rcases Φ.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨ψ, h1, h2⟩ := Φ.exists_min_image (fun φ => δ φ.1 φ.2.1 φ.2.2) hne
      exact ⟨_, hpos ψ h1, h2⟩
  obtain ⟨h₁, h1, h2⟩ := hmin
  refine ⟨h₁, h1, fun h h3 h4 => ?_⟩
  have key : ∀ φ ∈ Φ, ∀ᶠ n : ℝ in atTop, Variables.OnGood S.B U good' σ Z d e n fun X o r w b =>
      (Swaps.BoundedPaths X o v r w b 8 φ.1 φ.2.1 (C*(1+φ.1+φ.2.1)^k) (δ φ.1 φ.2.1 φ.2.2) φ.2.2 ∧
        Swaps.Connections X o v r w b 8 φ.1 (1/16) (C*(1+φ.1+φ.2.1)^k) (δ φ.1 φ.2.1 φ.2.2) φ.2.2 ∧
        Swaps.LongPaths X o v r w b 8 φ.1 (C*(1+φ.1+φ.2.1)^k) (δ φ.1 φ.2.1 φ.2.2) φ.2.2 (n ^ P)) ∧
      Swaps.Returns X o v r w b φ.1 h φ.2.2 := by
    intro φ hφ
    have h5 := h4.trans (h2 φ hφ)
    rw [eδ φ (hΦ φ hφ)] at h5 ⊢
    filter_upwards [(hδ φ (hΦ φ hφ)).2.1, (hδ φ (hΦ φ hφ)).2.2 h h3 h5] with n a1 a2
    exact fun D hD j j1 j2 z hz hg L hL i o =>
      ⟨a1 D hD j j1 j2 z hz hg L hL i o, a2 D hD j j1 j2 z hz hg L hL i o⟩
  filter_upwards [(Finset.eventually_all Φ).2 key] with n hn
  intro D hD j j1 j2 z hz hg L hL i o φ hφ
  obtain ⟨⟨b1, b2, b3⟩, b4⟩ := hn φ hφ D hD j j1 j2 z hz hg L hL i o
  exact ⟨b1, b2, b3, b4⟩

end TetrominoDeposition.Sh.Upright.Matching.Build
