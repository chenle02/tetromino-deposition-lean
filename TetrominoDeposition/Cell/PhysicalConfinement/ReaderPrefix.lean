/-
Le Chen. Ordinary positions determine entire closed spans. Book, Chapter 16 (E:tt-strip,
E:tt-strip-cost).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinement.ReaderGeometry
public import TetrominoDeposition.Cell.StripPathUnique

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace TetrominoDeposition.Cell.PhysicalConfinement

open Graphical Chord

namespace Reader

variable {n : Counts} {a : Bits} {x y q : ℤ} {t T : Time}
  {w : Set Time} {l : List ℤ} {z b ζ : ℝ} {top : Bool}

/-- A prefix covers the still unprocessed time interval strictly above r. -/
def kept (F : ℤ → Set Time) (n : Counts) (a : Bits) (y : ℤ)
    (w : Set Time) (t : Time) (l : List ℤ) :=
  ∀ r ≤ t, ∀ p e, l = p ++ e → ∀ i d,
    Route n (marks a) r y (w ∩ Ioi r) p i d → r ∉ F i

lemma vertical {F : ℤ → Set Time} (h : kept F n a y w t l)
    {s : Time} (hs : ∀ u ∈ w, cover n (marks a) y u → u ≤ s) :
    clearSpan F y s t := by
  intro r hr
  apply h r hr.2 [] l rfl y 0
  exact .stop (fun u hu hu' => (hs u hu.1 hu').not_gt (hr.1.trans_lt hu.2))

/-- The top of a recursive window is open. The route has a last
vertical segment of positive duration just below that top. -/
lemma left_span {s : Time} (h : Route n (marks a) 0 y w l x q)
    (hw : w = Ioo 0 s) (hp : 0 < s)
    (hk : ∀ r < s, ∀ p e, l = p ++ e → ∀ i d,
      Route n (marks a) r y (w ∩ Ioi r) p i d → r ∉ excluded T z b ζ i) :
    kept (excluded T z b ζ) n a y w s l := by
  subst w
  have hex : ∃ r₀ < s, ∀ u ∈ Ioo 0 s, cover n (marks a) y u → u ≤ r₀ := by
    cases h with
    | stop hn => exact ⟨0,hp,fun u hu hu' => (hn u hu hu').elim⟩
    | step hr _ _ hl => exact ⟨_,hr.2,hl⟩
  obtain ⟨r₀,hr,h₀⟩ := hex
  have quiet (r : Time) (hr' : r₀ ≤ r) :
      Route n (marks a) r y (Ioo 0 s ∩ Ioi r) [] y 0 :=
    .stop (fun u hu hu' => (h₀ u hu.1 hu').not_gt (hr'.trans_lt hu.2))
  intro r hrs p e he i d hi
  rcases hrs.eq_or_lt with rfl | hlt
  · have hh := StripPath.agree hi (quiet r hr.le) (e := e) (f := l) he.symm
    rw [hh.1]
    exact keep_limit hr fun u hu => hk u hu.2 [] l rfl y 0 (quiet u hu.1)
  exact hk r hlt p e he i d hi

end Reader

end TetrominoDeposition.Cell.PhysicalConfinement
