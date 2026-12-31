/-
Le Chen. Finite witnesses for maximum and slack using a single offer. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Lists

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)
open Variables (Scales)

variable {m : ℕ} {l : Layout m} {x y : ℤ} {s : ℝ} {p : History}
  {r : Fin m → ℝ} {P : History → Prop}

def Layout.admits (l : Layout m) (i : Fin m) (x y : ℤ) : Prop :=
  match l with
  | .free site => site i = x
  | .pairs ends => ends i = (x,y)

lemma Layout.price_iff : l.price r x y s ↔ ∃ i, l.admits i x y ∧ s = r i := by
  cases l with
  | free site =>
    constructor
    · rintro ⟨u,v,⟨i,hi,hu⟩,hv,hs⟩
      have h : (0:ℝ) = v := WithBot.coe_eq_coe.mp hv
      exact ⟨i,hi,by rw [hs,← h,add_zero,hu]⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨r i,0,⟨i,hi,rfl⟩,rfl,(add_zero _).symm⟩
  | pairs ends =>
    exact exists_congr (fun _ => and_congr_right fun _ => eq_comm)

lemma scores_iff : Scores P (l.price r) p s ↔
    P p ∧ ∃ i, l.admits i p.start p.finish ∧ s = r i + p.reward := by
  constructor
  · rintro ⟨hp,u,hu,rfl⟩
    obtain ⟨i,hi,rfl⟩ := Layout.price_iff.mp hu
    exact ⟨hp,i,hi,rfl⟩
  · rintro ⟨hp,i,hi,rfl⟩
    exact ⟨hp,_,Layout.price_iff.mpr ⟨i,hi,rfl⟩,rfl⟩

lemma maximum_iff {f : Price} :
    Maximum P f ↑s ↔ (∃ p, Scores P f p s) ∧
      ∀ q u, Scores P f q u → u ≤ s := by
  constructor
  · rintro (⟨_,h⟩ | ⟨u,hu,h⟩)
    · exact (WithBot.coe_ne_bot h).elim
    · obtain rfl := WithBot.coe_eq_coe.mp h
      exact ⟨hu.1,fun q t hq => hu.2 ⟨q,hq⟩⟩
  · rintro ⟨hp,h⟩
    exact Or.inr ⟨s,⟨hp,fun u ⟨q,hq⟩ => h q u hq⟩,rfl⟩

lemma maximum_unique {f : Price} {u : ℝ}
    (hs : Maximum P f ↑s) (hu : Maximum P f ↑u) : s = u := by
  obtain ⟨⟨p,hp⟩,h⟩ := maximum_iff.mp hs
  obtain ⟨⟨q,hq⟩,h'⟩ := maximum_iff.mp hu
  exact le_antisymm (h' _ _ hp) (h _ _ hq)

lemma contender_at {f : Price} {b : ℝ} (hs : Maximum P f ↑s) :
    Contender P f b p ↔ ∃ u, Scores P f p u ∧ s-u ≤ b := by
  constructor
  · rintro ⟨d,⟨t,u,ht,hp,rfl⟩,hd⟩
    exact ⟨u,hp,by rwa [maximum_unique hs ht]⟩
  · rintro ⟨u,hp,hu⟩
    exact ⟨_,⟨s,u,hs,hp,rfl⟩,hu⟩

end TetrominoDeposition.Shells.Diameter
