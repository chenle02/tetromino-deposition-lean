/-
Le Chen. A confined history is valid for either representative. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.FaceMatch

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (Tag AxisZ)

lemma time_mono : Monotone time := fun a b => Prod.Lex.monotone_fst a b
lemma earlier {a b : Layer} (h : time a < time b) : a < b := Prod.Lex.lt_iff.mpr (.inl h)

@[simp] lemma time_before (t : ℝ) : time (before t) = t := rfl
@[simp] lemma time_after (t : ℝ) : time (after t) = t := rfl
@[simp] lemma time_between : time between = 0 := rfl

lemma before_after (t : ℝ) : before t < after t :=
  Prod.Lex.lt_iff.mpr (.inr ⟨rfl,show (0:Fin 3) < 2 by decide⟩)

lemma before_between : before 0 < between :=
  Prod.Lex.lt_iff.mpr (.inr ⟨rfl,show (0:Fin 3) < 1 by decide⟩)

lemma between_after : between < after 0 :=
  Prod.Lex.lt_iff.mpr (.inr ⟨rfl,show (1:Fin 3) < 2 by decide⟩)

variable {X Y : AxisZ} {o : ZeroOption} {a b : Layer} {i : ℤ} {tag : Option Tag}

lemma required_layers (hr : Required X o i a b tag) :
    a < b ∧ time a = time b ∧ IsLayer o a ∧ IsLayer o b := by
  rcases hr with ⟨t,e,_,rfl,rfl,_⟩|⟨s,rfl,rfl,rfl,_⟩|⟨j,rfl,rfl,rfl,_⟩
  · exact ⟨before_after _,rfl,.inl rfl,.inr (.inl rfl)⟩
  · exact ⟨before_between,rfl,.inl rfl,.inr (.inr ⟨by simp,rfl⟩)⟩
  · exact ⟨between_after,rfl,.inr (.inr ⟨by simp,rfl⟩),.inr (.inl rfl)⟩

def Box (p : History) (o : ZeroOption) (w : ℝ) : Prop :=
  ∀ a, p.On o a → nearSite w (p.site a)

lemma Matches.symm {I : Band} {w : ℝ} (he : Matches I w X Y) : Matches I w Y X :=
  fun p hp => (he p hp).symm

lemma match_required {I : Band} {w : ℝ} (he : Matches I w X Y)
    (hx : RegularAxis X) (hy : RegularAxis Y) (cx : Clear I X) (cy : Clear I Y)
    (hl : left I ≤ time a) (hu : time b ≤ right I) (hi : nearSite w i)
    (hr : Required X o i a b tag) : Required Y o i a b tag := by
  rcases hr with ⟨t,e,h,rfl,rfl,rfl⟩ | h
  · exact .inl ⟨t,e,(match_launch (z := (i,e)) he hx hy cx cy hl hu hi).mp h,rfl,rfl,rfl⟩
  · exact .inr h

lemma valid_match {I : Band} {w : ℝ} {p : History} (he : Matches I w X Y)
    (hx : RegularAxis X) (hy : RegularAxis Y) (cx : Clear I X) (cy : Clear I Y)
    (hl : left I ≤ time p.first) (hu : time p.last ≤ right I) (hb : Box p o w)
    (hp : p.Valid X o) : p.Valid Y o := by
  obtain ⟨ha,hz,hle,ho,hsteps,hall⟩ := hp
  refine ⟨ha,hz,hle,ho,?_,?_⟩
  · intro d hd
    obtain ⟨had,hdz,a,ha,hr⟩ := hsteps d hd
    obtain ⟨ht,_,hi,_⟩ := required_layers hr
    exact ⟨had,hdz,a,ha,match_required he hx hy cx cy (hl.trans (time_mono ha))
      ((time_mono hdz).trans hu) (hb a ⟨hi,ha,ht.le.trans hdz⟩) hr⟩
  · intro a b z ha hbp hr
    obtain ⟨ht,_,hi,_⟩ := required_layers hr
    exact hall a b z ha hbp (match_required he.symm hy hx cy cx (hl.trans (time_mono ha))
      ((time_mono hbp).trans hu) (hb a ⟨hi,ha,ht.le.trans hbp⟩) hr)

end TetrominoDeposition.Shells.Variables
