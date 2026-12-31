/-
Le Chen. Ordinary histories away from the two steps at zero. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Stay

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ Tag)

variable {X : AxisZ} {o o' : ZeroOption} {a b c : Layer} {x : ℤ} {tag : Option Tag}
  {p : History}

lemma before_le (a : Layer) : before (time a) ≤ a :=
  Prod.Lex.le_iff.mpr (.inr ⟨rfl,Fin.zero_le _⟩)

lemma le_after (a : Layer) : a ≤ after (time a) :=
  Prod.Lex.le_iff.mpr (.inr ⟨rfl,show (ofLex a).2 ≤ (2:Fin 3) from Fin.le_last _⟩)

lemma before_layer (o : ZeroOption) (t : ℝ) : IsLayer o (before t) := .inl rfl
lemma after_layer (o : ZeroOption) (t : ℝ) : IsLayer o (after t) := .inr (.inl rfl)

lemma layer_all (ha : IsLayer none a) (o : ZeroOption) : IsLayer o a := by
  rcases ha with h|h|⟨h,_⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact (h rfl).elim

def Passive (a b : Layer) := b ≤ before 0 ∨ after 0 ≤ a

lemma Passive.sub (h : Passive a b) {d : Layer} (ha : a ≤ c) (hb : d ≤ b) : Passive c d :=
  h.imp (fun h => hb.trans h) (fun h => h.trans ha)

lemma Passive.not_between (h : Passive a a) : a ≠ between := by
  rintro rfl
  exact h.elim before_between.not_ge between_after.not_ge

lemma Passive.layer (h : Passive a a) (ha : IsLayer o a) (r : ZeroOption) : IsLayer r a := by
  rcases ha with ht|ht|⟨_,ht⟩
  · exact .inl ht
  · exact .inr (.inl ht)
  · exact (h.not_between ht).elim

lemma Passive.required (h : Passive a b) (hr : Required X o x a b tag) (r : ZeroOption) :
    Required X r x a b tag := by
  rcases hr with h'|⟨_,_,rfl,rfl,_⟩|⟨_,_,rfl,rfl,_⟩
  · exact Or.inl h'
  · exact (h.elim before_between.not_ge (before_after 0).not_ge).elim
  · exact (h.elim (before_after 0).not_ge between_after.not_ge).elim

lemma Passive.change (h : Passive p.first p.last) (hp : p.Valid X o) (r : ZeroOption) :
    p.Valid X r := by
  obtain ⟨ha,hb,hab,ho,hs,ht⟩ := hp
  refine ⟨(h.sub le_rfl hab).layer ha _, (h.sub hab le_rfl).layer hb _, hab, ho,?_,?_⟩
  · intro d hd
    obtain ⟨hv,he,a,ha,hr⟩ := hs d hd
    exact ⟨hv,he,a,ha,(h.sub ha he).required hr _⟩
  · intro a b z ha hb hr
    exact ht a b z ha hb ((h.sub ha hb).required hr _)

lemma Passive.endpoints {y : ℤ} (h : Passive a b) (hp : Endpoints X o a b x y p)
    (r : ZeroOption) : Endpoints X r a b x y p := by
  rcases hp with ⟨⟨hp,rfl,rfl⟩,rfl,rfl⟩
  exact ⟨⟨h.change hp r,rfl,rfl⟩,rfl,rfl⟩

end TetrominoDeposition.Shells.Variables
