/-
Le Chen. T:sh-order, I14c. Every entry of the three arrays in the two
windows is a finite, attained maximum: the comparison paths of the original
pass through each site of both windows.
-/
module

public import TetrominoDeposition.Sh.UprightMatchTarget
public import TetrominoDeposition.Sh.UprightMatch.Reaxis
public import TetrominoDeposition.Sh.UprightMatch.Shift
public import TetrominoDeposition.Sh.UprightMatch.AgreeTarget
public import TetrominoDeposition.Sh.UprightReconstructTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match
open Cell (AxisZ)
open Shells Shells.Variables

lemma shifted_of {X Y : ℤ → Set ℝ} {I : Set ℤ} (h : Windows.Offset X Y I)
    (hX : ∀ i ∈ I, (X i).Nonempty) : Matching.Shifted X Y I := by
  obtain ⟨c,h⟩ := h
  refine ⟨c,fun i hi => ?_⟩
  obtain ⟨r,h1,h2⟩ := h i hi
  rcases h1 with ⟨h1,-⟩ | ⟨m,h1,rfl⟩
  · exact absurd h1 (hX i hi).ne_empty
  · rw [← WithBot.coe_add] at h2
    rcases h2 with ⟨-,h2⟩ | ⟨m',h2,e⟩
    · exact absurd h2 WithBot.coe_ne_bot
    · exact ⟨m,h1,WithBot.coe_injective e ▸ h2⟩

variable {s t : System} {X : AxisZ} {S : Scales} {v r D h w B ζ : ℝ} {m : Bool → ℝ}

theorem finite_arrays (hX : Alike s X s.axis) (fs : Windows.Fits (Matching.pair S r D h w) s)
    (hc : Compared (onAxis s X) v r (S.W r) B h w ζ m)
    (H : Windows.Arrays (Matching.pair S r D h w) s t) :
    Matching.Arrays (Matching.pair S r D h w) s t := by
  obtain ⟨-,-,s1,s2,s3,s4⟩ := fs
  have ab : (Matching.pair S r D h w).a ≤ (Matching.pair S r D h w).b :=
    Prod.Lex.le_iff.mpr (.inl (s2.trans s3))
  have site {i : ℤ} (hi : |(i:ℝ)| ≤ w*S.W r) : i ∈ siteWindow 0 (w*S.W r) := by
    change |(i:ℝ)-0| ≤ _
    rwa [sub_zero]
  refine ⟨fun J => shifted_of (H.1 J) fun i hi => ?_,shifted_of H.2 fun i hi => ?_⟩
  · obtain ⟨g,⟨x₀,y,u,-,ho,hu,-⟩,-⟩ := hc J i (site hi)
    rw [← onAxis_arrivals hX (ab.trans s4)]
    exact ⟨_,u,g,hu.1,offered_iff.mpr (by rw [hu.2.1]; exact ho),hu.2.2,rfl⟩
  · obtain ⟨g,-,x₀,y,-,z,-,-,hz,-⟩ := hc true i (site hi)
    rw [← onAxis_continuations hX (s1.trans ab)]
    exact ⟨_,z,hz.1,hz.2.1,rfl⟩

end TetrominoDeposition.Sh.Upright.MatchPort
