/-
Le Chen. Use the same site order before and after each isolated launch. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.PackStep
public import TetrominoDeposition.Shells.Interior.BandChoice

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

namespace Pack

open Cell (AxisZ)

variable {ι : Type} {X : AxisZ} {p : ι → History}

lemma OnePost.ordered (h : OnePost p) (hx : RegularAxis X) (hp : ∀ i, (p i).Valid X none)
    {i j} (hj : (p i).start < (p j).start) :
    (p i).finish ≤ (p j).finish := by
  rcases h.cases hp i with hi | ⟨d,hd,⟨e,he⟩,_,hu,hi⟩ <;>
    rcases h.cases hp j with hf | ⟨d',hd',⟨f,hf⟩,hl,_,hr⟩
  · omega
  · omega
  · omega
  · rw [h i d hd j d' hd'] at he
    exact (hj.ne (congrArg Prod.fst (flow_unique hx he hf))).elim

lemma OnePost.layer (h : OnePost p) (hp : ∀ i, (p i).Valid X none) (c : Layer) :
    (∀ i, (p i).site c = (p i).finish) ∨ (∀ i, (p i).site c = (p i).start) := by
  by_cases hall : ∀ i, ∀ d ∈ (p i).steps, d.post ≤ c
  · left
    intro i
    unfold History.finish History.site
    rw [stamp_steps (x := c) (y := (p i).last) _ (fun d hd =>
      iff_of_true (hall i d hd) ((hp i).2.2.2.2.1 d hd).2.1)]
  push Not at hall
  obtain ⟨j,e,he,hc⟩ := hall
  right
  intro i
  cases hstep : (p i).steps with
  | nil => simp [History.site,History.word,hstep,Cell.tracedSites]
  | cons d l =>
    have hd : c < d.post := hc.trans_eq (h j e he i d (by simp [hstep]))
    simp [History.site,History.word,hstep,hd.not_ge,Cell.tracedSites]

variable [Fintype ι]

def key (p : ι → History) (i : ι) : ℤ ×ₗ ℤ ×ₗ Fin (Fintype.card ι) :=
  toLex ((p i).start,toLex ((p i).finish,Fintype.equivFin ι i))

lemma key_injective (p : ι → History) : Function.Injective (key p) :=
  fun _ _ h => (Fintype.equivFin ι).injective (congrArg (fun z => (ofLex (ofLex z).2).2) h)

lemma OnePost.key_site (h : OnePost p) (hx : RegularAxis X)
    (hp : ∀ i, (p i).Valid X none) (c : Layer) (i j : ι) (hle : key p i ≤ key p j) :
    (p i).site c ≤ (p j).site c := by
  rcases h.layer hp c with hh | hh <;> rw [hh,hh]
  · rcases Prod.Lex.le_iff.mp hle with hi | hi
    · exact h.ordered hx hp hi
    · exact Prod.Lex.monotone_fst _ _ hi.2
  · exact Prod.Lex.monotone_fst _ _ hle

end Pack

end TetrominoDeposition.Shells.Interior
