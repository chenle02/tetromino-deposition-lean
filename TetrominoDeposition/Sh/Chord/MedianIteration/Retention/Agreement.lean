/-
Le Chen. P:sh-chord A4b. Agreement of covering launches outside a strip. Book, Chapters 14 and
20. Adapted from Cell/StripAgreementCuts, StripAgreementRows, StripAgreementPair,
StripAgreementClosure and StripReplacementExterior.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Retention.Winding

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Marked

open Graphical Cell
open Cell.Chord (SlideList kickAt endsBy takeRows inStrip retainedRows relativeSite integer_strip)
open MarkReplace (refresh_early refresh_middle refresh_late)

variable {T a l t : Time} {v : SlideList} {f g h : Film} {c ν : ℝ} {W K : ℕ}

lemma off_child (hg : regular (frames (refreshChild a l v f g)))
    (hh : regular (frames (refreshChild a l v f h))) (ht : 0 < t)
    (ho : t ∉ Ioc a (a+l)) (z : ℤ) (e : Mark) :
    fired (refreshChild a l v f g) z t e ↔ fired (refreshChild a l v f h) z t e := by
  by_cases ha : t ≤ a
  · rw [← fire_early _ ht ha, ← fire_early (refreshChild a l v f h) ht ha,
      refreshChild_eq, refreshChild_eq, refresh_early a l f (windFilm (Cell.Chord.undoSlides v) g),
      refresh_early a l f (windFilm (Cell.Chord.undoSlides v) h)]
  have hb : a+l < t := lt_of_not_ge fun hb => ho ⟨lt_of_not_ge ha, hb⟩
  rw [← fire_late hg hb, ← fire_late hh hb, refreshChild_eq, refreshChild_eq,
    refresh_late a l f (windFilm (Cell.Chord.undoSlides v) g),
    refresh_late a l f (windFilm (Cell.Chord.undoSlides v) h)]

lemma in_child (hg : regular (frames (refreshChild a l v f g)))
    (hw : aligned l v c ν g) (ht : t ∈ Ioc a (a+l)) (z : ℤ) (e : Mark) :
    fired (refreshChild a l v f g) z t e ↔
      fired g (z+⌊c+ν*((t-a : Time) : ℝ)⌋) (t-a) e := by
  have hr : t-a ∈ Ioc 0 l :=
    ⟨tsub_pos_of_lt ht.1, tsub_le_iff_right.mpr (by rw [add_comm]; exact ht.2)⟩
  rw [← fire_excerpt hg ht.1 ht.2, refreshChild_eq,
    refresh_middle a l f (windFilm (Cell.Chord.undoSlides v) g), fire_early _ hr.1 hr.2]
  exact hw _ hr z e

lemma retained_fire {S : Set ℤ} {z : ℤ} (hz : z ∈ S) (p : Film × Film) (r : Time) (e : Mark) :
    fired (spliceRows S p) z r e ↔ fired p.1 z r e := by
  have hc : frames (spliceRows S p) z = frames p.1 z := by
    change (tape (spliceRows S p)).1 z = (tape p.1).1 z
    simp only [spliceRows_tape, takeRows, ite_eq_left hz]
  unfold fired fires ring
  rw [hc, spliceRows_tape]
  simp only [takeRows, ite_eq_left hz]

/-- At a written site the moving coordinate is between the coordinate
of the anchor and three units to its right. -/
lemma written_bounds {y z : ℤ} {e : Mark} (hy : y-z ∈ footprint e) (T t : Time) (ν : ℝ) :
    relativeSite T ν t z ≤ relativeSite T ν t y ∧
    relativeSite T ν t y ≤ relativeSite T ν t z + 3 := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp (footprint_range e _ hy)
  have h₁ : (0:ℝ) ≤ y-(z:ℝ) := by exact_mod_cast hl
  have h₂ : (y:ℝ)-z ≤ 3 := by exact_mod_cast hu
  unfold relativeSite
  constructor <;> linarith

lemma outside_row {i y z : ℤ} {e : Mark} (ht : t ∈ Ioc a (a+l))
    (hout : t ∉ halo T a l ν W i y) (hy : y-z ∈ footprint e) :
    z + ⌊-ν * ((T : ℝ) - a) + ν*((t-a : Time) : ℝ)⌋ ∈ (inStrip W i)ᶜ := by
  intro hin
  apply hout
  have h := (integer_strip i z W (-ν * ((T : ℝ) - a)) ν (t-a)).mpr hin
  rw [← show relativeSite T ν t z =
    (z:ℝ) + -ν * ((T : ℝ) - a) + ν*((t-a : Time) : ℝ) by
      rw [relativeSite, NNReal.coe_sub ht.1.le]
      ring] at h
  obtain ⟨hl,hu⟩ := written_bounds hy T t ν
  exact ⟨ht,by linarith [h.1],by linarith [h.2]⟩

/-- Row agreement for a single strip. The path test includes the halo
while the clocks themselves are partitioned by half-open intervals. -/
theorem stripAgreement (_hv : endsBy v l)
    (hk : ∃ H : Finset Time, ∀ r ∈ Ioc 0 l, r ∉ H → kickAt v r = ⌊-ν*((T:ℝ)-a)+ν*r⌋)
    {μ : Measure Mark} [IsProbabilityMeasure μ] {ρ : Measure Film} [IsProbabilityMeasure ρ]
    (hc : Inputs μ ρ frames flags) (W : ℕ) (i : ℤ) :
    ∀ᵐ f ∂ρ, ∀ᵐ p ∂ρ.prod ρ,
      let R := readChild a l v f
      let x := R (tape p.1)
      let x' := R (takeRows (inStrip W i)ᶜ (tape p.1) (tape p.2))
      ∀ y t, t ∈ Ioc 0 T → t ∉ halo T a l ν W i y → ∀ z e, y-z ∈ footprint e →
        (fires x.1 x.2 z t e ↔ fires x'.1 x'.2 z t e) := by
  obtain ⟨H,hk⟩ := hk
  have hs := splice_mp hc (inStrip W i)ᶜ
  have hp : MeasurePreserving Prod.fst (ρ.prod ρ) ρ := measurePreserving_fst
  have hr := (refreshChild_mp hc a l v).quasiMeasurePreserving.ae (regular_ae hc.1)
  filter_upwards [Measure.ae_ae_of_ae_prod hr] with f hf
  have h : ∀ᵐ g ∂ρ, regular (frames (refreshChild a l v f g)) ∧ aligned l v (-ν*((T:ℝ)-a)) ν g :=
    hf.and (aligned_ae hc hk)
  filter_upwards [hp.quasiMeasurePreserving.ae h, hs.quasiMeasurePreserving.ae h] with p h₁ h₂
  dsimp only
  intro y t ht hout z e hy
  rw [← spliceRows_tape, ← refreshChild_tape, ← refreshChild_tape]
  change fired (refreshChild a l v f p.1) z t e ↔
    fired (refreshChild a l v f (spliceRows (inStrip W i)ᶜ p)) z t e
  by_cases h : t ∈ Ioc a (a+l)
  · rw [in_child h₁.1 h₁.2 h, in_child h₂.1 h₂.2 h]
    exact (retained_fire (outside_row h hout hy) p (t-a) e).symm
  exact off_child h₁.1 h₂.1 ht.1 h z e

/-- A site is safe when every possible covering anchor is retained. -/
def outside (T a l : Time) (ν : ℝ) (W K : ℕ) (y : ℤ) : Set Time :=
  {t | t ∈ Ioc a (a+l) ∧ ¬ (|relativeSite T ν t y| + 4 < (K:ℝ)*W)}

lemma inside_row {y z : ℤ} {e : Mark} (ht : t ∈ Ioc a (a+l))
    (ho : t ∉ outside T a l ν W K y) (hy : y-z ∈ footprint e) :
    z + ⌊-ν * ((T:ℝ) - a) + ν*((t-a : Time) : ℝ)⌋ ∈ retainedRows W K := by
  have hb : |relativeSite T ν t y| + 4 < (K:ℝ)*W :=
    Classical.byContradiction fun hn => ho ⟨ht,hn⟩
  obtain ⟨hl,hu⟩ := written_bounds hy T t ν
  have h : relativeSite T ν t z ∈ Ico (-(K:ℝ)*W) (((K:ℝ)+1)*W) :=
    ⟨by linarith [neg_le_abs (relativeSite T ν t y)],
      by linarith [le_abs_self (relativeSite T ν t y), Nat.cast_nonneg (α := ℝ) W]⟩
  rw [show relativeSite T ν t z = (z:ℝ) +
      (-ν * ((T:ℝ) - a) + ν*((t-a : Time) : ℝ)) by
    rw [relativeSite, NNReal.coe_sub ht.1.le]
    ring] at h
  rw [retainedRows, mem_Ico, ← Int.floor_intCast_add, Int.le_floor, Int.floor_lt]
  exact_mod_cast h

lemma exterior (f : Film) (p : Film × Film) :
    let A := retainedRows W K
    let X := refreshChild a l v f
    let ok := fun g => regular (frames (X g)) ∧ aligned l v (-ν*((T:ℝ)-a)) ν g
    ok p.1 → ok (spliceRows A p) →
    ∀ y t, t ∈ Ioc 0 T → t ∉ outside T a l ν W K y → ∀ z e, y-z ∈ footprint e →
      (fired (X p.1) z t e ↔ fired (X (spliceRows A p)) z t e) := by
  intro A X ok h₁ h₂ y t ht ho z e hy
  by_cases h : t ∈ Ioc a (a+l)
  · unfold X
    rw [in_child h₁.1 h₁.2 h, in_child h₂.1 h₂.2 h]
    exact (retained_fire (inside_row h ho hy) p (t-a) e).symm
  exact off_child h₁.1 h₂.1 ht.1 h z e

end TetrominoDeposition.Sh.Link.Marked
