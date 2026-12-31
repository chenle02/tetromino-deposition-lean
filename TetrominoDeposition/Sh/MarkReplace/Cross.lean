/-
Le Chen. P:sh-chord A3, Chapter 20. Crossings of a clipped record use the physical tilt.
Moving a launch with its mark and shifting both endpoints preserves the entire piece pay.
Adapted from Cell/FilmProbe, FilmCross and FilmSplit.
-/
module

public import TetrominoDeposition.Sh.MarkReplace.Speed
public import TetrominoDeposition.Sh.MarkReplace.Refresh
public import TetrominoDeposition.Cell.LegCut
public import TetrominoDeposition.Cell.LegBound

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link.MarkReplace

open Graphical Cell
open Cell.Chord (piecePay)

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} {H : Cell.Chord.TailParameters}
  {t s u d l T : Time} {x y z k : ℤ} {i j : ℕ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V θ ξ B C L R ν Z A U Y o κ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g z₀ : Film}

def crossed (f : Film) (s : Time) (x y : ℤ) (w p : ℝ) :=
  ∃ k : ℤ, probe (initialWindow s) x y k (tape f) ∧ p = piecePay w x y k

lemma shift_probe (hf : readyFilm f) (t s : Time) (k : ℤ) (x y q : ℤ) :
    probe (initialWindow s) (x+k) (y+k) q (tape (roll k (excerpt t s f))) ↔
      probe (initialWindow s) x y q (tape (excerpt t s f)) := by
  have hr : good (late t f).val.1 := (resume_routes hf.1 t f.val.2).1
  rw [excerpt,roll_early]
  change probe (initialWindow s) (x+k) (y+k) q (stopped (shift (-k) (late t f).val.1)
    (shiftMarks (-k) (late t f).val.2) s) ↔
      probe (initialWindow s) x y q (stopped (late t f).val.1 (late t f).val.2 s)
  rw [past_probe (regular_shift hr.1 (-k)) _ (show (initialWindow s).val.2 ≤ s from le_rfl),
    past_probe hr.1 _ (show (initialWindow s).val.2 ≤ s from le_rfl)]
  simpa using (probe_shift (w:=initialWindow s) (x:=x+k) (y:=y+k) (q:=q)
    (b:=(late t f).val.2) hr (-k))

lemma crossed.roll (hf : readyFilm f) (h : crossed (excerpt t s f) s x y w p) (k : ℤ) :
    crossed (roll k (excerpt t s f)) s (x+k) (y+k) w p := by
  obtain ⟨q,hq,hp⟩ := h
  refine ⟨q,(shift_probe hf t s k _ _ _).mpr hq,?_⟩
  rw [hp]
  simp [piecePay]

lemma probe_excerpt (hf : readyFilm f) (t s : Time) (x y q : ℤ) :
    probe (initialWindow s) x y q (tape (excerpt t s f)) ↔
      (q : WithBot ℤ) ≤ passage (frames f) f.val.2 t (t+s) x y := by
  have hr := resume_routes hf.1 t f.val.2
  change probe (initialWindow s) x y q
    (stopped (resumeAt t (frames f,f.val.2)).1 (resumeAt t (frames f,f.val.2)).2 s) ↔ _
  rw [past_probe hr.1.1 _ (show (initialWindow s).val.2 ≤ s from le_rfl),probe_iff hr.1]
  have he (cs : List ℤ) (k : ℤ) := hr.2 (initialWindow s) y cs x k
  simp only [initialWindow,add_zero] at he
  simp only [weightsAt,mem_ofPred_eq,initialWindow,he]
  constructor
  · rintro ⟨k,⟨cs,h⟩,hq⟩
    exact (WithBot.coe_le_coe.mpr hq).trans (best_weight hf.1 le_self_add ⟨cs,h⟩)
  intro hp
  obtain ⟨k,e,cs,hk⟩ := optimal_weight hf.1 le_self_add
    (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le hp))
  rw [e,WithBot.coe_le_coe] at hp
  exact ⟨k,⟨cs,hk⟩,hp⟩

lemma cross_iff (hf : readyFilm f) :
    crossed (excerpt t s f) s x y w p ↔ leg (frames f) f.val.2 t (t+s) x y w p := by
  simp only [crossed,probe_excerpt hf,leg,piecePay]

lemma cross_early (hf : readyFilm f) :
    crossed (early t f) t x y w p ↔ leg (frames f) f.val.2 0 t x y w p := by
  simpa only [excerpt,late_zero,zero_add] using
    (cross_iff (t:=0) (s:=t) (x:=x) (y:=y) (w:=w) (p:=p) hf)

lemma cross_join (hf : readyFilm f) (h₁ : crossed (early t f) t x y w p)
    (h₂ : crossed (excerpt t s f) s y z w q) :
    crossed (early (t+s) f) (t+s) x z w (p+q) :=
  (cross_early hf).mpr (leg.join hf.1 bot_le le_self_add
    ((cross_early hf).mp h₁) ((cross_iff hf).mp h₂))

lemma cross_score (hf : readyFilm f) (h : crossed (early T f) T x 0 w p) :
    p ≤ filmScore T w f :=
  ((cross_early hf).mp h).to_output (v:=initialWindow T) hf.1 hf.2

lemma cross_start (hf : readyFilm f) (T : Time) (w : ℝ) :
    ∃ x, crossed (early T f) T x 0 w (filmScore T w f) :=
  ⟨_,(cross_early hf).mpr (winning_leg hf.1 hf.2 f.val.2 (initialWindow T) 0 .output w)⟩

lemma cross_cut (hf : readyFilm f) (h : crossed (early (t+s) f) (t+s) x y w p) :
    ∃ z u v, crossed (early t f) t x z w u ∧ crossed (excerpt t s f) s z y w v ∧
      p ≤ u+v := by
  obtain ⟨z,u,v,h₁,h₂,h₃⟩ := ((cross_early hf).mp h).cut hf.1
  exact ⟨z,u,v,(cross_early hf).mpr h₁,(cross_iff hf).mpr h₂,h₃⟩

lemma cross_begin_roll (hf : readyFilm f) (h : crossed (early t f) t x y w p) (k : ℤ) :
    crossed (early t (roll k f)) t (x+k) (y+k) w p := by
  have h' : crossed (excerpt 0 t f) t x y w p := by rwa [excerpt,late_zero]
  simpa only [excerpt,late_zero,roll_early] using crossed.roll hf h' k

def threeCrossings (f : Film) (t s l : Time) (w : ℝ) (z x y : ℤ) (p q r : ℝ) :=
  crossed (early t f) t z x w p ∧ crossed (excerpt t s f) s x y w q ∧
    crossed (excerpt (t+s) l f) l y 0 w r

lemma cross_three (hf : readyFilm f) (ht : t+s+l = T) (w : ℝ) :
    ∃ z x y p q r, threeCrossings f t s l w z x y p q r ∧ filmScore T w f ≤ p+q+r := by
  subst T
  obtain ⟨z,hz⟩ := cross_start hf (t+s+l) w
  obtain ⟨y,p,r,h₁,h₂,h₃⟩ := cross_cut hf hz
  obtain ⟨x,a,b,h₄,h₅,h₆⟩ := cross_cut hf h₁
  exact ⟨z,x,y,a,b,r,⟨h₄,h₅,h₂⟩,h₃.trans (add_le_add_left h₆ _)⟩

lemma bound_three (hf : readyFilm f) (ht : t+s+l = T)
    (h : threeCrossings f t s l w z x y p q r) : p+q+r ≤ filmScore T w f := by
  subst T
  exact cross_score hf (cross_join hf (cross_join hf h.1 h.2.1) h.2.2)

lemma outside_refresh (t s l : Time) (f g : Film) :
    early t (refresh t s f g) = early t f ∧
    excerpt (t+s) l (refresh t s f g) = excerpt (t+s) l f :=
  ⟨refresh_early _ _ _ _,congrArg (early l) (refresh_late t s f g)⟩

lemma score_three (hf : readyFilm f) (hg : readyFilm g) (ht : t+s+l = T)
    (h₀ : early t f = early t g) (h₁ : excerpt t s f = excerpt t s g)
    (h₂ : excerpt (t+s) l f = excerpt (t+s) l g) (w : ℝ) :
    filmScore T w f ≤ filmScore T w g := by
  obtain ⟨z,x,y,p,q,r,h,h'⟩ := cross_three hf ht w
  apply h'.trans
  apply bound_three (z:=z) (x:=x) (y:=y) hg ht
  rwa [threeCrossings,← h₀,← h₁,← h₂]

end TetrominoDeposition.Sh.Link.MarkReplace
