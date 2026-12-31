/-
Le Chen. Common maximizing initial sites and the first change. Book, Chapters 13, 14 and 15.
For the comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by
Scott Armstrong. -/
module

public import TetrominoDeposition.Cell.ChangeDetectionTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {n : Counts} {α : unitInterval}
  {y i j : ℤ} {u : ℝ} {s t r : Time} {B R : Bits} {W : List Letter}
  {h : Profile ℝ} {Z : Board}

/-- Reward only the designated site. -/
def bonus (h : Profile ℝ) (j : ℤ) : Profile ℝ := fun i => if i = j then h i + 1 else h i

lemma bonus_route (hn : good n) (B : Bits) (t : Time) (y : ℤ) (u : ℝ) (j : ℤ) :
    winsFrom n B t y u j ↔ flow realStep n (marks B) 0 (initialLine u) t y + 1 ≤
      flow realStep n (marks B) 0 (bonus (initialLine u) j) t y := by
  have hs := profile_max (b:=marks B) (s:=0) (t:=t) (y:=y) hn (initialLine u)
  have hb := profile_max (b:=marks B) (s:=0) (t:=t) (y:=y) hn (bonus (initialLine u) j)
  constructor
  · rintro ⟨p,hp,rfl,he⟩
    have hx := hb.2 (mem_image_of_mem _ hp)
    simp only [offer,bonus,ite_true] at hx he
    rw [← he]
    linarith
  · intro h
    obtain ⟨p,hp,he⟩ := hb.1
    have hx := hs.2 (mem_image_of_mem _ hp)
    have hj : p.2.1 = j := by
      by_contra hne
      simp only [offer,bonus,ite_eq_right hne] at he hx
      linarith
    refine ⟨p,hp,hj,le_antisymm hx ?_⟩
    simp only [offer,bonus,ite_eq_left hj] at he ⊢
    linarith

lemma bonus_board {x r : ℝ} (g : evaluates Z h x) (gb : evaluates Z (bonus h j) r) :
    Z j + (h j:Value) = (x:Value) ↔ x+1 ≤ r := by
  constructor
  · intro hj
    have hu : Z j + (bonus h j j : Value) ≤ (r:Value) := gb.2 ⟨j,rfl⟩
    rw [bonus,ite_eq_left rfl,WithBot.coe_add,← add_assoc,hj,← WithBot.coe_add] at hu
    exact WithBot.coe_le_coe.mp hu
  · intro he
    obtain ⟨i,hi⟩ := gb.1
    have hg : Z i + (h i:Value) ≤ (x:Value) := g.2 ⟨i,rfl⟩
    have hij : i = j := by
      by_contra hn
      simp only [bonus,ite_eq_right hn] at hi
      rw [hi,WithBot.coe_le_coe] at hg
      linarith
    subst i
    change Z j + (bonus h j j : Value) = (r:Value) at hi
    rw [bonus,ite_eq_left rfl,WithBot.coe_add,← add_assoc] at hi
    apply le_antisymm hg
    apply (WithBot.add_le_add_iff_right (by simp : ((1:ℝ):Value) ≠ ⊥)).mp
    rw [hi,← WithBot.coe_add]
    exact WithBot.coe_le_coe.mpr he

end Competition

end TetrominoDeposition.Cell
