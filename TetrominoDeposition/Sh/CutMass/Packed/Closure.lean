/- Le Chen. A4 for square anchors. Apply A3 at each scale and use
the same clipped test in the counting and strip estimates. -/
module

public import TetrominoDeposition.Sh.CutMass.Packed.Root
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply

open Graphical Shells Anchor
open Shells.Variables (Scales)

open Packed
open Shells.Variables (radius)
open Addition (clip)

universe u

theorem testsFromAddition : TestsFromAddition.{u} := by
  intro ha g S hg hs K hK p hp ξ hξ
  obtain ⟨B,hB,horder⟩ := orders ha g S hg hs p hK hξ
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.1 horder
  let R := max 1 r₀
  have hR : 1 ≤ R := le_max_left _ _
  refine ⟨R,root B p,hR,root_pos B p,?_⟩
  intro d Ω _ P _ N hn
  have get (j : ℕ) : ∃ G : Point → Set Counts, (∀ z, MeasurableSet (G z)) ∧
      (R ≤ radius j → Order S d (g 0) K (radius j) ξ P N p B G) := by
    by_cases hj : R ≤ radius j
    · obtain ⟨G,hG⟩ := hr₀ _ ((le_max_right _ _).trans hj) d Ω P N hn
      exact ⟨G,hG.1,fun _ => hG⟩
    · exact ⟨fun _ => univ,fun _ => MeasurableSet.univ,fun h => (hj h).elim⟩
  choose G hG hpass using get
  refine ⟨fun j z => (clip d.T z (radius j) (S.W (radius j)) ∘ N) ⁻¹' G j z,
    fun j z => (hG j z).preimage ((clip_meas _ _ _ _).comp hn.1),?_,?_⟩
  · intro I z hi₀ hd
    exact strip_bound hn hξ d I z (fun j => S.W (radius j)) (fun j => (G j (z j))ᶜ)
      (fun j hj => zero_le_one.trans (hR.trans (hi₀ j hj).1))
      (fun j _ => (hG j _).compl)
      (fun j hj => (hpass j (hi₀ j hj).1).2.1 _ (hi₀ j hj).2) hd
  · intro j hj F hi₀ hf
    exact to_bound hn hp hB (zero_lt_one.trans_le (hR.trans hj)) (hpass j hj) hi₀ hf

theorem packedTests (ha : LocalAddition.{u}) : PackedTests.{u} :=
  testsFromAddition ha

end TetrominoDeposition.Sh.Cuts.Parts.Supply
