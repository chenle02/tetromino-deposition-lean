/-
Le Chen. P:sh-chord A3, Chapter 20. For an optimal path the old piece obeys the loss bound.
Connect the same endpoints on fresh input at physical tilt o+w. Adapted from Cell/GridEnds,
FilmLink and InsertWitness.
-/
module

public import TetrominoDeposition.Sh.MarkReplace.Insert
public import TetrominoDeposition.Sh.MarkReplace.Grid

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link.MarkReplace

open Graphical Cell
open Cell.Chord (tiltLoss bestValue objective piecePay gridTime)

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} {H : Cell.Chord.TailParameters}
  {t s u d l T : Time} {x y z k : ℤ} {i j : ℕ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V θ ξ B C L R ν Z A U Y o κ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g z₀ : Film}

def pieceChoice (f : Film) (T t s l : Time) (v : ℝ → ℝ) (o a w E e : ℝ) :=
  ∃ z x y p r,
    crossed (early t f) t z x (o+w) p ∧ crossed (excerpt (t+s) l f) l y 0 (o+w) r ∧
    tiltLoss v a s ((x:ℝ)-y) w ≤ E ∧
    filmScore T (o+w) f ≤ p+((s:ℝ)*v w - tiltLoss v a s ((x:ℝ)-y) w + e)+r

lemma choose_piece (hf : readyFilm f) (hi : i < j) (ht : t = gridTime s i)
    (hl : t+s+l = gridTime s j)
    (h₀ : markControl (frames f) f.val.2 v o a w ν C A R h D Z (gridTime s j) s j) :
    pieceChoice f (gridTime s j) t s l v o a w (R^4*h) (C*A*h) := by
  obtain ⟨X,Y,ho⟩ := grid_attained hf s j (o+w)
  obtain ⟨p,r,hp,hr,he⟩ := end_sections hf hi ho ht hl
  obtain ⟨_,_,hd⟩ := h₀ X Y ho
  obtain ⟨_,_,_,hl',hu⟩ := hd i hi
  exact ⟨X 0,X i,X (i+1),p,r,hp,hr,hl',he.trans_le
    (add_le_add_left (add_le_add_right hu _) _)⟩

/-- A fresh crossing from x to y includes the centre contribution o(x-y).
The residual w(x-y) then converts its value to pay at o+w. -/
def links (f : Film) (s : Time) (v : ℝ → ℝ) (o a e : ℝ) (x y : ℤ) :=
  ∃ k ∈ weightsAt (frames f) f.val.2 0 s x y,
    bestValue v a s ((x:ℝ)-y) - 54*e ≤ (k:ℝ) + o*((x:ℝ)-y)

lemma links.cross (hf : readyFilm f) (hs : links f s v o a e x y) (w : ℝ) :
    ∃ p, crossed (early s f) s x y (o+w) p ∧
      (s:ℝ)*v w-tiltLoss v a s ((x:ℝ)-y) w-54*e ≤ p := by
  obtain ⟨k,hk,h⟩ := hs
  refine ⟨piecePay (o+w) x y k,(cross_early hf).mpr ⟨k,best_weight hf.1 bot_le hk,rfl⟩,?_⟩
  unfold tiltLoss objective piecePay
  linarith only [h]

lemma refresh_test (ht : t+s+l = T) (h : pieceChoice f T t s l v o a w E c) (e : ℝ) :
    ∃ x y : ℤ, tiltLoss v a s ((x:ℝ)-y) w ≤ E ∧
    ∀ g : Film, readyFilm g → readyFilm (refresh t s f g) → links g s v o a e x y →
      filmScore T (o+w) f ≤ filmScore T (o+w) (refresh t s f g)+ (c+54*e) := by
  obtain ⟨z,x,y,p,r,hp,hr,hl,he⟩ := h
  refine ⟨x,y,hl,?_⟩
  intro g hg hu hm
  obtain ⟨q,hq,hq'⟩ := links.cross hg hm w
  have hb : threeCrossings (refresh t s f g) t s l (o+w) z x y p q r := by
    rw [threeCrossings,refresh_early,refresh_middle,(outside_refresh t s l f g).2]
    exact ⟨hp,hq,hr⟩
  linarith only [he,hq',bound_three hu ht hb]

def insertSuccess (f g b : Film) (t s d T : Time) (k m : ℤ) (v : ℝ → ℝ) (o w h e : ℝ) :=
  filmScore T (o+w) (slide t s k f) + 2*(d:ℝ)*v w-2*(h+54*e) ≤
    filmScore (T+(d+d)) (o+w) (expandFilm t s d m (f,g,b))

lemma insert_test {m : ℤ} (ht : t+s+l = T)
    (hf : readyFilm (slide t s k f))
    (h₁ : tiltLoss v a d ((m:ℝ)+k) w ≤ h)
    (h₂ : tiltLoss v a d ((m:ℝ)-k) w ≤ h) (e : ℝ) :
    ∃ x₁ y₁ x₂ y₂ : ℤ,
      tiltLoss v a d ((x₁:ℝ)-y₁) w ≤ h ∧ tiltLoss v a d ((x₂:ℝ)-y₂) w ≤ h ∧
      ∀ g b, readyFilm g → readyFilm b → readyFilm (expandFilm t s d m (f,g,b)) →
        links g d v o a e x₁ y₁ → links b d v o a e x₂ y₂ → insertSuccess f g b t s d T k m v o w h e := by
  obtain ⟨z,x,y,p,q,r,ho,he⟩ := cross_three hf ht (o+w)
  have h₃ : tiltLoss v a d (((x+(m+m):ℤ):ℝ)-(x+(m-k):ℤ)) w ≤ h := by
    convert h₁ using 2
    push_cast
    ring
  have h₄ : tiltLoss v a d (((y+(m-k):ℤ):ℝ)-y) w ≤ h := by
    convert h₂ using 2
    push_cast
    ring
  refine ⟨_,_,_,_,h₃,h₄,?_⟩
  intro g b hg hb hu hg' hb'
  obtain ⟨X,hX,h₅⟩ := links.cross hg hg' w
  obtain ⟨Y,hY,h₆⟩ := links.cross hb hb' w
  have ht' : t+d+s+d+l = T+(d+d) := by rw [← ht]; ac_rfl
  have hh := insert_path ht' hf hu ho hX hY
  unfold insertSuccess
  linarith only [hh,he,h₃,h₄,h₅,h₆]

end TetrominoDeposition.Sh.Link.MarkReplace
