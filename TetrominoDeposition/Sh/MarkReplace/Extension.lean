/-
Le Chen. P:sh-chord A3, Chapter 20. A single extension compares the unshifted score and the
shifted score. Adapted from Cell/SuccessCost and CompareExtension.
-/
module

public import TetrominoDeposition.Sh.MarkReplace.Sections

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link.MarkReplace

open Graphical Cell
open Cell.Chord (WithinCost cost_sections within_ae tiltLoss)

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} {H : Cell.Chord.TailParameters}
  {t s u d l T : Time} {x y z k : ℤ} {i j : ℕ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V θ ξ B C L R ν Z A U Y o κ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g z₀ : Film}

lemma insert_cost {m : ℤ} (hc : Inputs μ ρ frames labels) (ht : t+s+l = T)
    (h₁ : tiltLoss v a d ((m:ℝ)+k) w ≤ h)
    (h₂ : tiltLoss v a d ((m:ℝ)-k) w ≤ h)
    (hl : uniformLinks ρ d v o a w h e Y) (hy : 0 ≤ Y) :
    WithinCost (ρ.prod (ρ.prod ρ)) (Y+Y) (fun p =>
      insertSuccess p.1 p.2.1 p.2.2 t s d T k m v o w h e) := by
  have ha := expand_mp hc t s d m
  have hb := slide_mp hc t s k
  have hp : MeasurePreserving Prod.fst (ρ.prod (ρ.prod ρ)) ρ := measurePreserving_fst
  have hu := (film_score_ae hc (T+(d+d)) (o+w)).comp_quasiMeasurePreserving ha.quasiMeasurePreserving
  have hv := (film_score_ae hc T (o+w)).comp_quasiMeasurePreserving
    (hb.comp hp).quasiMeasurePreserving
  have hr := film_ready hc
  have hs := Measure.ae_ae_of_ae_prod (ha.quasiMeasurePreserving.ae hr)
  have hg : MeasurePreserving Prod.fst (ρ.prod ρ) ρ := measurePreserving_fst
  have hj : MeasurePreserving Prod.snd (ρ.prod ρ) ρ := measurePreserving_snd
  rw [← zero_add (Y+Y)]
  refine cost_sections ?_ (within_ae le_rfl (hb.quasiMeasurePreserving.ae hr))
    (add_nonneg hy hy) ?_
  · simp only [insertSuccess,not_le]
    exact nullMeasurableSet_lt hu ((hv.add aemeasurable_const).sub aemeasurable_const)
  filter_upwards [hs] with f hf
  intro hf'
  obtain ⟨x,y,z,u,hx,hy',he⟩ := insert_test ht hf' h₁ h₂ e
  apply (((hl x y hx).pull hg).both ((hl z u hy').pull hj)).mp
  filter_upwards [hf,hg.quasiMeasurePreserving.ae hr,hj.quasiMeasurePreserving.ae hr]
    with p hh hp' hp''
  exact fun h => he p.1 p.2 hp' hp'' hh h.1 h.2

def trimBound (f : Film) (T d : Time) (w V e : ℝ) :=
  filmScore (T+(d+d)) w f ≤ filmScore T w (late (d+d) f)+2*(d:ℝ)*V+e

def translatedTest (t s d T : Time) (k m : ℤ) (w c : ℝ) (p : Film × Film × Film) :=
  max (filmScore T w p.1) (filmScore T w (slide t s k p.1)) ≤
    filmScore T w (late (d+d) (expandFilm t s d m p))+c

lemma compare_extension {m : ℤ} (hc : Inputs μ ρ frames labels)
    (ht : t+s+l = T) (hl : uniformLinks ρ d v o a w h e Y) (hy : 0 ≤ Y)
    (h₀ : tiltLoss v a d m w ≤ h)
    (h₁ : tiltLoss v a d ((m:ℝ)+k) w ≤ h)
    (h₂ : tiltLoss v a d ((m:ℝ)-k) w ≤ h)
    (hu : WithinCost ρ (Y+Y) (fun f => trimBound f T d (o+w) (v w) c)) :
    WithinCost (ρ.prod (ρ.prod ρ)) (6*Y) (translatedTest t s d T k m (o+w) (2*(h+54*e)+c)) := by
  have hh := insert_cost (k:=0) (m:=m) hc ht (by simpa using h₀) (by simpa using h₀) hl hy
  have hj := insert_cost hc ht h₁ h₂ hl hy
  have h₃ := hu.pull (expand_mp hc t s d m)
  refine (((hh.both hj).both h₃).relax (by linarith :
    Y+Y+(Y+Y)+(Y+Y) ≤ 6*Y)).mp ?_
  refine Eventually.of_forall ?_
  rintro ⟨f,g,b⟩ ⟨⟨hx,hy'⟩,hz⟩
  simp only [insertSuccess,slide_zero,trimBound] at hx hy' hz
  unfold translatedTest
  simp only
  apply max_le <;> linarith only [hx,hy',hz]

end TetrominoDeposition.Sh.Link.MarkReplace
