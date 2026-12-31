/-
Le Chen. Proof of L:mix-cost: a shift of the ages. The clocks up to a
time come from one copy, the clocks after it from a second one. The paths after this time are
those of the second copy, so a bound for windows from the age e + a on, uniform over the
clocks of one fraction, gives the bound for windows from the age e on. Book, Chapter 19. Used
for the windows near the age 0.
-/
module

public import TetrominoDeposition.Mix.Costs.Records
import TetrominoDeposition.Cell.ElapsedRings
import TetrominoDeposition.Ages.BandCurvature
import TetrominoDeposition.Ages.SlabCut
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.Costs

open Graphical Cell Cell.PhysicalModulus
open Ages (Diagram)

/-- The launches of z are those of z' from the time a on, with the time counted from a. -/
def Later (a : Time) (z z' : Catalogue) : Prop :=
  ∀ t i g, fires z.1 z.2 i t g ↔ fires z'.1 z'.2 i (a + t) g

lemma Later.cover {a : Time} {z z' : Catalogue} (h : Later a z z') (t : Time) (x : ℤ) :
    cover z.1 z.2 x t ↔ cover z'.1 z'.2 x (a + t) := by
  simp only [Graphical.cover, h t]

lemma Later.route {a s : Time} {z z' : Catalogue} (h : Later a z z') {w : Set Time} {x y q : ℤ}
    {cs : List ℤ} (hr : Route z.1 z.2 s x w cs y q) :
    Route z'.1 z'.2 (a + s) x ((fun t => a + t) '' w) cs y q := by
  induction hr with
  | stop no => exact .stop (by rintro _ ⟨v, hv, rfl⟩ hc; exact no v hv ((h.cover v _).2 hc))
  | step hu fire hit last read tail ih =>
    rw [image_const_add_Ioo] at ih
    refine .step (mem_image_of_mem _ hu) ((h _ _ _).1 fire) hit ?_ read ih
    rintro _ ⟨v, hv, rfl⟩ hc
    exact add_le_add_right (last v hv ((h.cover v _).2 hc)) a

lemma Later.route_back {a s : Time} {z z' : Catalogue} (h : Later a z z') {w : Set Time}
    {x y q : ℤ} {cs : List ℤ}
    (hr : Route z'.1 z'.2 (a + s) x ((fun t => a + t) '' w) cs y q) :
    Route z.1 z.2 s x w cs y q := by
  generalize hW : (fun t => a + t) '' w = W at hr
  induction hr generalizing w with
  | stop no =>
    subst hW
    exact .stop fun v hv hc => no _ (mem_image_of_mem _ hv) ((h.cover v _).1 hc)
  | step hu fire hit last read tail ih =>
    subst hW
    obtain ⟨u, hu, rfl⟩ := hu
    refine .step hu ((h _ _ _).2 fire) hit (fun v hv hc => ?_) read
      (ih (image_const_add_Ioo a s u))
    exact (add_le_add_iff_left a).1 (last _ (mem_image_of_mem _ hv) ((h.cover v _).1 hc))

lemma later_iff {a s : Time} {z z' : Catalogue} (h : Later a z z') {w : Set Time} {x y q : ℤ}
    {cs : List ℤ} : Route z.1 z.2 s x w cs y q ↔
      Route z'.1 z'.2 (a + s) x ((fun t => a + t) '' w) cs y q := ⟨h.route, h.route_back⟩

section Two

universe v

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- The time up to a from the first copy, the time after a from the second. -/
def twoRecord (a : Time) (p : S × S) : Catalogue := glue a (whole X p.1) (whole X p.2)

lemma twoRecord_meas (a : Time) : Measurable (twoRecord X a) :=
  (glue_meas a).comp (((whole_meas X).comp measurable_fst).prodMk
    ((whole_meas X).comp measurable_snd))

theorem two_law (a : Time) :
    (X.law.prod X.law).map (twoRecord X a) = X.law.map (whole X) :=
  glue_law X a (whole_meas X) (whole_meas X) rfl rfl

/-- The clocks of the two copies. -/
def twoCopies (a : Time) : Diagram (S × S) where
  α := X.α
  pos := X.pos
  law := X.law.prod X.law
  prob := inferInstance
  N p := smooth (twoRecord X a p).1
  B p := project (twoRecord X a p).2
  clocks := by
    have m := twoRecord_meas X a
    refine clocks_same X.clocks (smooth_meas.comp (measurable_fst.comp m))
      (project_measurable.comp (measurable_snd.comp m)) ?_ ?_
    · have r : Measurable fun z : Catalogue => (smooth z.1, project z.2) :=
        (smooth_meas.comp measurable_fst).prodMk (project_measurable.comp measurable_snd)
      refine (Measure.map_map r m).symm.trans ?_
      rw [two_law, Measure.map_map r (whole_meas X)]
      refine Measure.map_congr ((good_ae X).mono fun ω h => ?_)
      exact Prod.ext (smooth_self (fun i => (h.1 i).2.1) (counts_right h.1)) rfl
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (good_ae X),
        Measure.quasiMeasurePreserving_snd.ae (good_ae X)] with p h1 h2 i
      refine ⟨?_, smooth_mono _ i, smooth_cadlag _ i⟩
      have e : smooth (twoRecord X a p).1 = (twoRecord X a p).1 := smooth_self
        (glue_mono (fun i => (h1.1 i).2.1) fun i => (h2.1 i).2.1)
        (glue_right (fun i => (h2.1 i).1) (counts_right h1.1) (counts_right h2.1))
      rw [e]
      change (if (0:Time) ≤ a then X.N p.1 i 0 else _) = 0
      rw [ite_eq_left zero_le]
      exact (h1.1 i).1

lemma two_whole (a : Time) {p : S × S} (h1 : regular (X.N p.1)) (h2 : regular (X.N p.2)) :
    whole (twoCopies X a) p = twoRecord X a p := by
  refine Prod.ext (smooth_self (glue_mono (fun i => (h1 i).2.1) fun i => (h2 i).2.1)
    (glue_right (fun i => (h2 i).1) (counts_right h1) (counts_right h2))) (funext fun j => ?_)
  have c : ((twoRecord X a p).2 j).1 = 19 := by
    change (if _ then _ else _ : Mark).1 = 19
    split_ifs <;> rfl
  exact Prod.ext c.symm rfl

/-- After the cut the launches are those of the second copy. No launch falls on the cut. -/
lemma copies_later (a : Time) {p : S × S} (h1 : regular (X.N p.1)) (h2 : regular (X.N p.2))
    (h : Calm (twoCopies X a) a p) : Later a (whole X p.2) (whole (twoCopies X a) p) := by
  have e : resumeAt a (whole (twoCopies X a) p) = whole X p.2 := by
    rw [two_whole X a h1 h2]
    exact resume_glue a _ fun i => (h2 i).1
  intro t i g
  rcases eq_zero_or_pos t with rfl | ht
  · rw [add_zero]
    exact ⟨fun k => absurd k.1.1 (lt_irrefl _), fun k => absurd k.1 (h.2 i)⟩
  · rw [← e]
    exact resume_fire h.1 ht

end Two

section Move

variable {S S' : Type*} [MeasurableSpace S] [MeasurableSpace S'] {X : Diagram S} {Y : Diagram S'}

lemma between_later (hα : Y.α = X.α) {r f a : ℝ} (hr : 0 ≤ r) (hf : 0 ≤ f) (ha : 0 ≤ a)
    {w : Set Time} (hw : Between X r f w) :
    Between Y (r + a) (f + a) ((fun t => X.physical a + t) '' w) := by
  rw [between_same hα]
  unfold Between
  rw [add_comm r, add_comm f, X.physical_add ha hr, X.physical_add ha hf,
    ← image_const_add_Ioo, ← image_const_add_Icc]
  exact ⟨image_mono hw.1, image_mono hw.2⟩

lemma piece_later (hα : Y.α = X.α) {ω : S} {ω' : S'} {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (h : Later (X.physical a) (whole X ω) (whole Y ω')) {w : Set Time} {x y q : ℤ} {V : Set ℤ} :
    pieceOn X r w x y q V ω ↔
      pieceOn Y (r + a) ((fun t => X.physical a + t) '' w) x y q V ω' := by
  unfold pieceOn
  rw [physical_same hα, add_comm r, X.physical_add ha hr]
  generalize X.physical r = c at *
  generalize X.physical a = b at *
  have inj : Function.Injective fun t : Time => b + t := add_right_injective b
  have e1 : (fun t => b + t) '' w ∩ Ioi (b + c) = (fun t => b + t) '' (w ∩ Ioi c) := by
    rw [image_inter inj]
    ext v
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, k⟩
      exact ⟨⟨t, ht, rfl⟩, ⟨t, (add_lt_add_iff_left b).1 k, rfl⟩⟩
    · rintro ⟨k, ⟨t, ht, rfl⟩⟩
      exact ⟨k, (add_lt_add_iff_left b).2 ht⟩
  have e2 : (fun t => b + t) '' w ∩ {b + c} = (fun t => b + t) '' (w ∩ {c}) := by
    rw [image_inter inj, image_singleton]
  have key (s : Time) (u : Set Time) (x y q : ℤ) (V : Set ℤ) :
      Ring.Confined.traceLine (X.N ω) (X.B ω) s u x y q V ↔
        Ring.Confined.traceLine (Y.N ω') (Y.B ω') (b + s) ((fun t => b + t) '' u) x y q V :=
    exists_congr fun cs => and_congr_left fun _ => later_iff h
  unfold Ring.Box.segment
  simp only [e1, e2, ← key]

/-- The bounds of E:mix-53 from the age e + a on give those of the later clocks from e on. -/
lemma costs_later (hα : Y.α = X.α) {ω : S} {ω' : S'} {e a T : ℝ} (he : 0 ≤ e) (ha : 0 ≤ a)
    (h : Later (X.physical a) (whole X ω) (whole Y ω')) {A : ℝ → ℝ}
    {t₀ qs lam ε C : ℝ} {p : ℕ} {u z : ℝ}
    (hY : ω' ∈ costsHold Y A t₀ qs lam ε C p (e + a) T u z) :
    ω ∈ costsHold X A t₀ qs lam ε C p e T u z := by
  intro r f x y her hrf hf
  have hr : 0 ≤ r := he.trans her
  have hf0 : 0 ≤ f := hr.trans hrf.le
  have hd : f + a - (r + a) = f - r := by ring
  have hh := hY (r + a) (f + a) x y (by linarith) (by linarith) (by linarith)
  simp only [hd] at hh
  obtain ⟨h1, h2⟩ := hh
  have v := Diagram.speed_same Y X hα
  refine ⟨fun w hw q V hp => ?_, fun k1 k2 w l1 l2 => ?_⟩
  · have := h1 _ (between_later hα hr hf0 ha hw) q V ((piece_later hα hr ha h).1 hp)
    rw [hd, cost_same hα] at this
    simpa only [cutDual, v] using this
  · have hw := between_later hα hr hf0 ha (X := X) ⟨l1, l2⟩
    obtain ⟨q, V, hp, hq⟩ := h2 k1 k2 _ hw.1 hw.2
    refine ⟨q, V, (piece_later hα hr ha h).2 hp, ?_⟩
    have e1 : Y.d = X.d := by simp only [Diagram.d, hα]
    have e2 : Y.drift = X.drift := by simp only [Diagram.drift, hα, e1]
    simpa only [hd, v, e1, e2] using hq

end Move

/-- **The shift of the ages.** A bound for the failures of E:mix-53 on the window
(e + a, e + a + T), for all clocks of the fraction of X, is one for the window (e, e + T). -/
theorem costs_shift {S : Type*} [MeasurableSpace S] (X : Diagram S) (A : ℝ → ℝ)
    (t₀ qs lam ε C : ℝ) (p : ℕ) {e a T δ : ℝ} (u z : ℝ) (he : 0 ≤ e) (ha : 0 ≤ a) (_hT : 0 ≤ T)
    (bound : ∀ Y : Diagram (S × S), Y.α = X.α →
      Y.law.real (costsHold Y A t₀ qs lam ε C p (e + a) T u z)ᶜ ≤ δ) :
    X.law.real (costsHold X A t₀ qs lam ε C p e T u z)ᶜ ≤ δ := by
  let b := X.physical a
  let Y := twoCopies X b
  let F := (costsHold X A t₀ qs lam ε C p e T u z)ᶜ
  refine le_trans ?_ (bound Y rfl)
  have e1 : X.law F = (X.law.prod X.law) (univ ×ˢ F) := by
    rw [Measure.prod_prod, measure_univ, one_mul]
  rw [measureReal_def, measureReal_def, e1]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (good_ae X),
    Measure.quasiMeasurePreserving_snd.ae (good_ae X), calm_ae Y b] with ω h1 h2 h3 hω hY
  exact hω.2 (costs_later (X := X) (ω := ω.2) (Y := Y) rfl he ha (copies_later X b h1.1 h2.1 h3) hY)

end TetrominoDeposition.Mix.Costs
