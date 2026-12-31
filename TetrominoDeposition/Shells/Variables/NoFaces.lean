/-
Le Chen. The assigned axes are regular and clear at every dyadic face. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.TransferLaw
public import TetrominoDeposition.Shells.Variables.Slab

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ Tag Bits RecordZ)
open Graphical (Counts Time)

lemma half_regular {X : AxisZ} (h : ∀ b, HalfSupport (side b X)) :
    RegularAxis X :=
  ⟨total X.1,total X.2,recolour X.1,recolour X.2,(h true).2.1,(h false).2.1,
    Prod.ext (restore (h true).1) (restore (h false).1)⟩

lemma half_no_ring {x : RecordZ} (h : HalfSupport x) (i : ℤ) (e : Bool) (k : ℕ) :
    ¬Graphical.ring (fun j t => (x (j,e) t).toNat) i (radius k).toNNReal := by
  have he : (fun j t => (x (j,e) t).toNat) = Cell.stream e (total x) (recolour x) :=
    funext fun j => funext fun t => (stream_decode h.1 j t e).symm
  rw [he,Cell.stream_ring h.2.1]
  exact fun hj => h.2.2 k i hj.1

lemma clear_time {X : AxisZ} (h : ∀ b, HalfSupport (side b X)) {t : ℝ}
    (ht : t = 0 ∨ ∃ k, |t| = radius k) (z : Tag) : ¬ Launch X t z := by
  rcases ht with rfl|⟨k,hk⟩
  · simp [Launch, Graphical.ring]
  · unfold Launch
    dsimp only
    rw [hk]
    split
    · exact half_no_ring (h true) _ _ k
    · exact half_no_ring (h false) _ _ k

lemma clear_all {X : AxisZ} (h : ∀ b, HalfSupport (side b X)) (I : Band) :
    Clear I X := by
  have hi : inner I = 0 ∨ |inner I| = radius (level I) := by
    rw [abs_of_nonneg (inner_nonneg I)]
    unfold inner
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have ho : |outer I| = radius I.2 := by rw [outer_eq,abs_of_pos (radius_pos _)]
  intro z
  constructor <;> apply clear_time h
  · unfold left
    split
    · exact hi.imp_right fun e => ⟨_,e⟩
    · exact Or.inr ⟨_,(abs_neg _).trans ho⟩
  · unfold right
    split
    · exact Or.inr ⟨_,ho⟩
    · exact hi.imp (fun e => by rw [e,neg_zero]) fun e => ⟨_,(abs_neg _).trans e⟩

end TetrominoDeposition.Shells.Variables
