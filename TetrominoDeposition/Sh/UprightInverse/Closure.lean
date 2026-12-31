/- Le Chen. I9, Chapter 20. -/
module

public import TetrominoDeposition.Sh.UprightInverse.Comparison
public import TetrominoDeposition.Sh.UprightInverse.Search.Closure

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh

open Upright Upright.Inverse

universe u

/-- I9c, with strict doubling supplied by the shortfall search. -/
theorem uprightComparison : UprightComparison.{u} :=
  comparison_of strictDoubling

/-- L:sh-i9 from the I1 to I6 interfaces and the two moment bounds of I8. -/
theorem uprightInverse (I₁ : UprightGrowth.{u}) (I₂ : UprightEquilibrium.{u})
    (I₃a : UprightMeanPower.{u}) (I₃b : UprightNearZero.{u})
    (I₄a : UprightEnvelopeFromTilts.{u}) (I₄b : UprightSecantsFromEnvelope.{u})
    (I₅ : UprightContactsFromScales.{u}) (I₆ : UprightLowerFromContacts.{u})
    (F : FlatMoments.{u}) (Q : Spatial.ProfileMoments.{u}) : UprightInverse.{u} := by
  have s := I₂ I₁
  have z := I₃b I₁ s I₃a
  have e := I₄a I₁ s I₃a z
  have k := I₄b I₁ s I₃a z e
  have m := I₅ I₁ s I₃a z e k
  obtain ⟨g, hg, -, -⟩ := I₁.2.1
  obtain ⟨sol, tails⟩ := uprightTails I₁ s I₃a z e k m (I₆ I₁ s I₃a z e k m) F Q g hg
  obtain ⟨hv, cmp⟩ := uprightComparison I₁ s I₃a z F Q
  refine ⟨g, hg, sol, hv, fun B hB => ?_⟩
  have T := tails B hB
  have S := uprightSignedPaths I₁ s I₃a z e k F g B hg hB T
  exact ⟨T, S, cmp g B hg hB T S⟩

end TetrominoDeposition.Sh
