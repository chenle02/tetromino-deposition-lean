/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.GridSection

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {t s u d l T : Time} {x y z k : ℤ} {i j : ℕ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V θ ξ B C L R ν Z A U Y : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g z₀ : Film}

lemma end_sections {X₁ Y₁ : ℕ → ℤ} (hf : readyFilm f) (hi : i < j)
    (h : optimalPieces (frames f) f.val.2 w (gridTime s j) s j X₁ Y₁)
    (ht : t = gridTime s i) (hl : t+s+l = gridTime s j) :
    ∃ p r, crossed (early t f) t (X₁ 0) (X₁ i) w p ∧
      crossed (excerpt (t+s) l f) l (X₁ (i+1)) 0 w r ∧
      filmScore (gridTime s j) w f = p + piecePay w (X₁ i) (X₁ (i+1)) (Y₁ i) + r := by
  have hg : followsGrid f s j X₁ Y₁ := h.2.1
  let F := gridPaySum w X₁ Y₁
  refine ⟨F i,F j-F (i+1),?_,?_,?_⟩
  · rw [cross_early hf,ht]
    have he := grid_section hf hg w (Nat.zero_le i) hi.le
    simpa [gridTime,gridPaySum,F] using he
  · rw [cross_iff hf,hl,ht,← grid_succ]
    have he := grid_section hf hg w (Nat.succ_le_of_lt hi) le_rfl
    rw [h.1] at he
    exact he
  have he : F j = filmScore (gridTime s j) w f := h.2.2
  have he' : F (i+1) = F i+piecePay w (X₁ i) (X₁ (i+1)) (Y₁ i) := Finset.sum_range_succ _ _
  rw [← he,he']
  ring

def pieceChoice (f : Film) (T t s l : Time) (v : ℝ → ℝ) (a w E e : ℝ) :=
  ∃ z x y p r,
    crossed (early t f) t z x w p ∧ crossed (excerpt (t+s) l f) l y 0 w r ∧
    tiltLoss v a s ((x:ℝ)-y) w ≤ E ∧
    filmScore T w f ≤ p+((s:ℝ)*v w - tiltLoss v a s ((x:ℝ)-y) w + e)+r

lemma choose_piece (hf : readyFilm f) (hi : i < j) (ht : t = gridTime s i)
    (hl : t+s+l = gridTime s j)
    (h₀ : partitionControl (frames f) f.val.2 v a w ν C A R h D Z (gridTime s j) s j) :
    pieceChoice f (gridTime s j) t s l v a w (R^4*h) (C*A*h) := by
  obtain ⟨X,Y,ho⟩ := grid_attained hf s j w
  obtain ⟨p,r,hp,hr,he⟩ := end_sections hf hi ho ht hl
  obtain ⟨_,_,hd⟩ := h₀ X Y ho
  obtain ⟨_,_,_,hl',hu⟩ := hd i hi
  exact ⟨X 0,X i,X (i+1),p,r,hp,hr,hl',he.trans_le
    (add_le_add_left (add_le_add_right hu _) _)⟩

end Chord

end TetrominoDeposition.Cell
