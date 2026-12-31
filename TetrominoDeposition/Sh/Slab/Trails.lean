/- Le Chen. Counting restricted offers and ties on the same trails as the one-cell process. -/
module

public import TetrominoDeposition.Sh.SlabPathTarget
public import TetrominoDeposition.Sh.PathProof

@[expose] public section
noncomputable section

set_option autoImplicit false
open MeasureTheory Set Function
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Slab
open Graphical Cell Endgame

variable {n : Counts} {b : Bits} {s t u : Time} {x y z q : ℤ} {cs : List ℤ}
  {ρ v r : ℝ} {X : Profile ℝ} {k : Cut}

lemma near_iff (p : Trail) : Near k y r p.1 p.2.1 ↔ Within k y r p := by
  cases k <;> exact Iff.rfl

lemma totals_eq : totals ρ n b s y X (Near k y r) =
    total ρ X '' {p ∈ routes n (marks b) 0 s y | Within k y r p} := by
  ext v
  constructor
  · rintro ⟨l,i,a,⟨⟨q,hq⟩,rfl⟩,hw,rfl⟩
    exact ⟨(l,i,q),⟨hq,(near_iff _).mp hw⟩,rfl⟩
  · rintro ⟨⟨l,i,q⟩,⟨hp,hw⟩,rfl⟩
    exact ⟨l,i,_,⟨⟨q,hp⟩,rfl⟩,(near_iff (l,i,q)).mpr hw,rfl⟩

lemma exit_iff : exits ρ k y r n b s X ↔
    ∃ p ∈ routes n (marks b) 0 s y, total ρ X p = run ρ n b 0 X s y ∧ ¬Within k y r p := by
  constructor
  · rintro ⟨l,i,a,⟨⟨q,hq⟩,rfl⟩,hw,he⟩
    exact ⟨(l,i,q),hq,he.symm,mt (near_iff _).mpr hw⟩
  · rintro ⟨⟨l,i,q⟩,hp,he,hw⟩
    exact ⟨l,i,_,⟨⟨q,hp⟩,rfl⟩,mt (near_iff (l,i,q)).mp hw,he.symm⟩

lemma zero_total {p : Trail} (hp : p ∈ routes n (marks b) 0 s y) :
    total 0 X p = Endgame.offer X p := by
  obtain ⟨l,i,q⟩ := p
  exact congrArg (X i + ·) ((zero_moves.mpr hp).2.symm)

theorem recovery : SlabRecovery := by
  intro n b s y X
  have he : run 0 n b 0 X s y = height n b s y X := by
    rw [run,cellRecovery.1]; rfl
  refine ⟨he,?_⟩
  intro k r
  constructor
  · rw [boxed,totals_eq,limited]
    exact congrArg sSup (Set.image_congr fun _ hp => zero_total hp.1)
  · rw [exit_iff,he,missed]
    exact exists_congr fun p => and_congr_right fun hp => by rw [zero_total hp]

end TetrominoDeposition.Sh.Slab
