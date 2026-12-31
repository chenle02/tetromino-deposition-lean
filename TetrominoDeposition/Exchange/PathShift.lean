/-
Le Chen. Translation of histories in time. Used to read the slab of P:tt-common, Chapter
16, on the backward times of the price family. Only launches in the slab matter.
-/
module

public import TetrominoDeposition.Shells.CuttingPlanarity.Closure
public import TetrominoDeposition.Shells.PassageAgreement.Closure

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Exchange

open Shells

variable {X Y : Cell.AxisZ} {s t : ℝ} {c d : Layer} {p : History}

/-- Move a layer by s, keeping its side of the launch. -/
def moveLayer (s : ℝ) (c : Layer) : Layer := toLex ((ofLex c).1 + s,(ofLex c).2)

lemma moveLayer_before : moveLayer s (before t) = before (t+s) := rfl
lemma moveLayer_after : moveLayer s (after t) = after (t+s) := rfl

lemma moveLayer_le : moveLayer s c ≤ moveLayer s d ↔ c ≤ d := by
  obtain ⟨⟨a,i⟩,rfl⟩ := toLex.surjective c
  obtain ⟨⟨b,j⟩,rfl⟩ := toLex.surjective d
  simp [moveLayer,Prod.Lex.toLex_le_toLex]

lemma moveLayer_lt : moveLayer s c < moveLayer s d ↔ c < d := by
  rw [← not_le,← not_le,moveLayer_le]

lemma moveLayer_neg : moveLayer (-s) (moveLayer s c) = c := by
  obtain ⟨⟨a,i⟩,rfl⟩ := toLex.surjective c
  simp [moveLayer]

lemma moveLayer_neg' : moveLayer s (moveLayer (-s) c) = c := by
  simpa using moveLayer_neg (s := -s) (c := c)

lemma moveLayer_inj : moveLayer s c = moveLayer s d ↔ c = d :=
  ⟨fun h => by rw [← moveLayer_neg (s := s) (c := c),h,moveLayer_neg],congrArg _⟩

lemma moveLayer_isLayer (h : IsLayer none c) : IsLayer none (moveLayer s c) := by
  rcases h with h | h | h
  · rw [h,moveLayer_before]; exact .inl rfl
  · rw [h,moveLayer_after]; exact .inr (.inl rfl)
  · exact absurd rfl h.1

def moveStep (s : ℝ) (d : Decision) : Decision := ⟨moveLayer s d.post,d.tag,d.move⟩

def movePath (s : ℝ) (p : History) : History :=
  ⟨moveLayer s p.first,moveLayer s p.last,p.start,p.steps.map (moveStep s)⟩

lemma movePath_word : (movePath s p).word = p.word := by
  simp [History.word,movePath,moveStep,Function.comp_def]

lemma movePath_reward : (movePath s p).reward = p.reward := by
  simp only [History.reward,movePath,List.map_map]
  rfl

lemma movePath_site (c : Layer) : (movePath s p).site (moveLayer s c) = p.site c := by
  unfold History.site
  rw [movePath_word]
  congr 1
  simp only [movePath,List.takeWhile_map,List.length_map]
  congr 2
  funext d
  simp only [comp_apply,moveStep,moveLayer_le]

lemma movePath_finish : (movePath s p).finish = p.finish := movePath_site _

lemma movePath_neg : movePath (-s) (movePath s p) = p := by
  simp [movePath,moveLayer_neg,moveStep,Function.comp_def]

lemma movePath_restrict (a b : Layer) :
    (movePath s p).restrict (moveLayer s a) (moveLayer s b) = movePath s (p.restrict a b) := by
  unfold History.restrict
  rw [movePath_site]
  simp only [movePath,List.filter_map]
  congr 2
  refine List.filter_congr fun d _ => ?_
  simp only [comp_apply,moveStep,moveLayer_le,moveLayer_lt]

/-- The launches of the two axes agree on the slab, up to the translation. -/
def SameLaunches (s : ℝ) (a b : Layer) (X Y : Cell.AxisZ) : Prop :=
  ∀ t i e, a ≤ before t → after t ≤ b → (Launch Y (t+s) (i,e) ↔ Launch X t (i,e))

lemma SameLaunches.symm {a b : Layer} (h : SameLaunches s a b X Y) :
    SameLaunches (-s) (moveLayer s a) (moveLayer s b) Y X := by
  intro t i e ha hb
  have h1 : before t = moveLayer s (before (t+-s)) := by rw [moveLayer_before]; simp
  have h2 : after t = moveLayer s (after (t+-s)) := by rw [moveLayer_after]; simp
  rw [h1,moveLayer_le] at ha
  rw [h2,moveLayer_le] at hb
  simpa using (h (t+-s) i e ha hb).symm

lemma required_ordinary {i : ℤ} {a b : Layer} {z : Option Cell.Tag} :
    Required X none i a b z ↔
      ∃ t e, Launch X t (i,e) ∧ a = before t ∧ b = after t ∧ z = some (i,e) := by
  simp [Required]

lemma movePath_valid (hp : p.Valid X none) (h : SameLaunches s p.first p.last X Y) :
    (movePath s p).Valid Y none := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hp
  refine ⟨moveLayer_isLayer h1,moveLayer_isLayer h2,moveLayer_le.mpr h3,?_,?_,?_⟩
  · exact List.pairwise_map.mpr (h4.imp fun h => moveLayer_lt.mpr h)
  · intro d' hd'
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hd'
    obtain ⟨ha,hb,a,hfa,hr⟩ := h5 d hd
    refine ⟨ha,moveLayer_le.mpr hb,moveLayer s a,moveLayer_le.mpr hfa,?_⟩
    rw [movePath_site]
    obtain ⟨t,e,hl,rfl,hpost,hz⟩ := required_ordinary.mp hr
    refine required_ordinary.mpr ⟨t+s,e,(h t _ e hfa (hpost ▸ hb)).mpr hl,rfl,?_,hz⟩
    change moveLayer s d.post = _
    rw [hpost,moveLayer_after]
  · intro a b z ha hb hr
    obtain ⟨t,e,hl,rfl,rfl,rfl⟩ := required_ordinary.mp hr
    have e1 : before t = moveLayer s (before (t+-s)) := by rw [moveLayer_before]; simp
    have e2 : after t = moveLayer s (after (t+-s)) := by rw [moveLayer_after]; simp
    rw [e1] at ha hl ⊢
    rw [e2] at hb ⊢
    rw [movePath_site] at hl ⊢
    have ha' := moveLayer_le.mp ha
    have hb' := moveLayer_le.mp hb
    have hl' : Launch X (t+-s) (p.site (before (t+-s)),e) :=
      (h (t+-s) _ e ha' hb').mp (by simpa using hl)
    obtain ⟨d,hd,hd1,hd2⟩ := h6 _ _ _ ha' hb'
      (required_ordinary.mpr ⟨t+-s,e,hl',rfl,rfl,rfl⟩)
    exact ⟨moveStep s d,List.mem_map_of_mem hd,by change moveLayer s d.post = _; rw [hd1],hd2⟩

lemma movePath_across {a b : Layer} (hp : p.Across X none a b) (h : SameLaunches s a b X Y) :
    (movePath s p).Across Y none (moveLayer s a) (moveLayer s b) := by
  obtain ⟨hv,rfl,rfl⟩ := hp
  exact ⟨movePath_valid hv h,rfl,rfl⟩

/-- Every path of the translated slab is a translated path. -/
lemma of_moved {a b : Layer} {q : History} (h : SameLaunches s a b X Y)
    (hq : q.Across Y none (moveLayer s a) (moveLayer s b)) :
    ∃ p : History, p.Across X none a b ∧ q = movePath s p := by
  refine ⟨movePath (-s) q,?_,?_⟩
  · have := movePath_across hq h.symm
    rwa [moveLayer_neg,moveLayer_neg] at this
  · simpa using (movePath_neg (s := -s) (p := q)).symm

end TetrominoDeposition.Exchange
