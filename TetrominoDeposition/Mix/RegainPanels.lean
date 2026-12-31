/-
Le Chen. L:mix-n-55, the dictionary. A panel of the film over the sticky ages e to e + t is a
route of one copy, with the same steps and √α times its cost. A connection of the film is a
connection of one copy up to a null set, so both have the same probability. The joins of
L:mix-a35 give paths between any two layers, not only between faces. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.FilmCharge
public import TetrominoDeposition.Mix.GainTests
public import TetrominoDeposition.Shells.GainLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Regain

open Graphical (Time Route regular ring)
open Ages (Diagram)
open Shells Shells.PassageAgreement Shells.GainLinks Shells.GainLaw
open Repeated

section Paths

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {ω : S} {u : Cell.RecordZ} {e t : ℝ}
  {p : History}

lemma panel_ends (he : 0 ≤ e) (ht : 0 ≤ t) {Y : Cell.AxisZ} :
    Diameter.panel (-(X.physical (e + t) : ℝ)) (t / X.α) Y p ↔
      p.Across Y none (pre (X.physical (e + t))) (pre (X.physical e)) := by
  have := window_ends (X := X) (r := e) (f := e + t) he (by linarith) (p := p) (Y := Y)
  rwa [add_sub_cancel_left] at this

/-- The cost of a panel, in sticky units. -/
lemma panel_cost {a : ℝ} {Y : Cell.AxisZ} (hp : Diameter.panel a (t / X.α) Y p) :
    X.d * p.cost (launchSpeed X) = pathCost X t p.reward := by
  rw [← cost_scale, History.cost, History.duration, hp.2.1, hp.2.2]
  change X.d * (launchSpeed X * (a + t / X.α - a) - p.reward) = _
  rw [add_sub_cancel_left]

lemma panel_route (hn : regular (X.N ω)) (he : 0 ≤ e) (ht : 0 ≤ t)
    (hp : Diameter.panel (-(X.physical (e + t) : ℝ)) (t / X.α) (axis (X.N ω) (X.B ω) u) p) :
    Route (X.N ω) (Cell.marks (X.B ω)) (X.physical e) p.start
      (Ioc (X.physical e) (X.physical (e + t))) p.word p.finish p.reward := by
  have := route_pre hn ((panel_ends he ht).1 hp)
  rwa [window_pre] at this

lemma route_panel (hn : regular (X.N ω)) (u : Cell.RecordZ) (he : 0 ≤ e) (ht : 0 ≤ t)
    {x y q : ℤ} {cs : List ℤ} (h : Route (X.N ω) (Cell.marks (X.B ω)) (X.physical e) x
      (Ioc (X.physical e) (X.physical (e + t))) cs y q) :
    ∃ p, Diameter.panel (-(X.physical (e + t) : ℝ)) (t / X.α) (axis (X.N ω) (X.B ω) u) p ∧
      p.start = x ∧ p.finish = y ∧ p.word = cs ∧ p.reward = q := by
  rw [← window_pre] at h
  obtain ⟨ds, hv, hw, hf, hr⟩ := of_route hn u (pre_layer _)
    (pre_le_pre.2 (physical_le (by linarith : e ≤ e + t))) h
  exact ⟨path (pre (X.physical (e + t))) (X.physical e) x ds, (panel_ends he ht).2 ⟨hv, rfl, rfl⟩,
    rfl, hf, hw, hr⟩

/-- A connection of one copy gives a panel of the film. -/
lemma connects_panel (hn : regular (X.N ω)) (u : Cell.RecordZ) (he : 0 ≤ e) (ht : 0 ≤ t)
    {x y : ℤ} {K : ℝ} (h : Connects X e (e + t) x y K ω) :
    ∃ p, Diameter.panel (-(X.physical (e + t) : ℝ)) (t / X.α) (axis (X.N ω) (X.B ω) u) p ∧
      p.start = x ∧ p.finish = y ∧ X.d * p.cost (launchSpeed X) ≤ K := by
  obtain ⟨q, V, hp, hK⟩ := h (Ioc (X.physical e) (X.physical (e + t))) Ioo_subset_Ioc_self
    Ioc_subset_Icc_self
  obtain ⟨cs, hr, -⟩ := (Ring.Box.segment_ordinary _ _ _ _ _ _ _ _).1 hp
  obtain ⟨p, h₁, h₂, h₃, -, h₄⟩ := route_panel hn u he ht hr
  rw [add_sub_cancel_left] at hK
  exact ⟨p, h₁, h₂, h₃, by rw [panel_cost h₁, h₄]; exact hK⟩

/-- Two ages at which almost surely no launch occurs. -/
lemma quiet_ends (X : Diagram S) (r f : ℝ) : ∀ᵐ ω ∂X.law, regular (X.N ω) ∧
    (∀ i, ¬ ring (X.N ω) i (X.physical r)) ∧ ∀ i, ¬ ring (X.N ω) i (X.physical f) := by
  filter_upwards [regular_all X, quiet_all X (X.physical r), quiet_all X (X.physical f)]
    with ω h₁ h₂ h₃ using ⟨h₁, h₂, h₃⟩

/-- Paths between any two layers, from the joins of L:mix-a35. The error ξ pays for a short wait. -/
theorem join_layers (hn : regular (X.N ω)) (hX : RegularAxis (axis (X.N ω) (X.B ω) u))
    {c c' : Layer} (lc : IsLayer none c) (lc' : IsLayer none c') {e₀ A D K z ξ : ℝ}
    (hω : ω ∈ joinsNear X e₀ t A D K z) (he : 0 ≤ e₀) (ht : 0 < t) {x y : ℤ}
    (h₁ : time c' ≤ -(e₀ / X.α)) (h₂ : -((e₀ + D * t) / X.α) ≤ time c)
    (h₃ : t / X.α ≤ time c' - time c) (h₄ : time c' - time c ≤ 2 * t / X.α)
    (hx : |(x:ℝ) - z| ≤ D * A ^ 2) (hy : |(y:ℝ) - z| ≤ D * A ^ 2) (hξ : 0 < ξ) :
    ∃ p, Endpoints (axis (X.N ω) (X.B ω) u) none c c' x y p ∧
      X.d * p.cost (launchSpeed X) ≤ K + ξ := by
  have hα := X.pos
  have hd : 0 < X.d := Real.sqrt_pos.2 hα
  have hv := film_speed_nonneg X
  set r := X.α * -time c' with hr
  set f := X.α * -time c with hf
  have r₁ : r / X.α = -time c' := by rw [hr]; field_simp
  have f₁ : f / X.α = -time c := by rw [hf]; field_simp
  have i₁ : e₀ ≤ r := by
    rw [hr, ← div_le_iff₀' hα]; linarith
  have i₂ : f ≤ e₀ + D * t := by
    rw [hf, ← le_div_iff₀' hα]; linarith
  have i₃ : t ≤ f - r := by
    have := (div_le_iff₀' hα).1 h₃
    rw [hr, hf]; linarith
  have i₄ : f - r ≤ 2 * t := by
    have := (le_div_iff₀' hα).1 h₄
    rw [hr, hf]; linarith
  obtain ⟨δ, hδ, hδt, hδξ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ t / 2 ∧
      X.d * (launchSpeed X * (δ / X.α)) ≤ ξ := by
    have hc : 0 < X.d * launchSpeed X / X.α + 1 := by positivity
    refine ⟨min (t / 2) (ξ / (X.d * launchSpeed X / X.α + 1)), by positivity, min_le_left _ _, ?_⟩
    set δ := min (t / 2) (ξ / (X.d * launchSpeed X / X.α + 1))
    have h1 : δ * (X.d * launchSpeed X / X.α + 1) ≤ ξ := (le_div_iff₀ hc).1 (min_le_right _ _)
    have h2 : 0 ≤ δ := by positivity
    calc _ = δ * (X.d * launchSpeed X / X.α) := by ring
      _ ≤ ξ := by linarith
  have hr0 : 0 ≤ r := he.trans i₁
  have hs0 : 0 ≤ f - δ - r := by linarith
  have key := hω r (f - δ) x y i₁ (by linarith) (by linarith) (by linarith) hx hy
  rw [show f - δ = r + (f - δ - r) by ring] at key
  obtain ⟨p, hp, h5, h6, h7⟩ := connects_panel hn u hr0 hs0 key
  have hp' := (panel_ends hr0 hs0).1 hp
  rw [show r + (f - δ - r) = f - δ by ring] at hp'
  have a₁ : ((X.physical (f - δ) : Time) : ℝ) = f / X.α - δ / X.α := by
    rw [physical_coe (by linarith), sub_div]
  have a₂ : ((X.physical r : Time) : ℝ) = r / X.α := physical_coe hr0
  have hδα : 0 < δ / X.α := div_pos hδ hα
  have b₁ : c ≤ pre (X.physical (f - δ)) := by
    refine Prod.Lex.le_iff.2 (.inl ?_)
    change time c < -((X.physical (f - δ) : Time) : ℝ)
    rw [a₁, f₁]; linarith
  have b₂ : pre (X.physical r) ≤ c' := by
    have e₁ : pre (X.physical r) = Shells.before (time c') := by
      change Shells.before (-((X.physical r : Time) : ℝ)) = _
      rw [a₂, r₁, neg_neg]
    rw [e₁]
    rcases lc' with h | h | h
    · exact h.ge
    · rw [h]
      exact Prod.Lex.toLex_le_toLex.2 (.inr ⟨rfl, by simp⟩)
    · exact absurd rfl h.1
  obtain ⟨p', hp1, hp2⟩ := Shells.Repeat.widen (v := launchSpeed X) hX ⟨hp', h5, h6⟩ lc lc' b₁ b₂
  refine ⟨p', hp1, ?_⟩
  have t₁ : time (pre (X.physical r)) - time (pre (X.physical (f - δ))) =
      time c' - time c - δ / X.α := by
    change -((X.physical r : Time) : ℝ) - -((X.physical (f - δ) : Time) : ℝ) = _
    rw [a₁, a₂, f₁, r₁]; ring
  rw [t₁, sub_sub_cancel] at hp2
  have := mul_le_mul_of_nonneg_left hp2 hd.le
  rw [mul_add] at this
  linarith

end Paths

section Law

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

lemma copies_axis : ∀ᵐ w ∂X.law.prod X.law, RegularAxis (copies X w) := by
  filter_upwards [copies_regular X (a := 0) one_pos ∅] with w h using h.1

lemma copy_real (C : Set S) :
    (X.law.prod X.law).real {w : S × S | w.2 ∈ C} = X.law.real C := by
  have := second_copy X Cᶜ
  rw [compl_compl] at this
  rw [← this]
  congr 1
  ext w; simp

/-- An event of one copy that the film reads by a measurable set has the probability of that set. -/
lemma film_section {E : Set Cell.AxisZ} (hE : MeasurableSet E) {C : Set S}
    (h : ∀ᵐ w ∂X.law.prod X.law, copies X w ∈ E ↔ w.2 ∈ C) :
    NullMeasurableSet C X.law ∧ ((X.law.prod X.law).map (copies X)).real E = X.law.real C := by
  have := X.prob
  constructor
  · obtain ⟨ω', hω'⟩ := (Measure.ae_ae_of_ae_prod h).exists
    have hm : MeasurableSet {ω | copies X (ω', ω) ∈ E} :=
      ((copies_meas X).comp measurable_prodMk_left) hE
    exact hm.nullMeasurableSet.congr hω'
  · rw [map_measureReal_apply (copies_meas X) hE]
    rw [← copy_real X C]
    exact measureReal_congr (h.mono fun w hw => hw)

/-- A connection of the film is a connection of one copy. -/
theorem links_film {e t : ℝ} (he : 0 ≤ e) (ht : 0 ≤ t) (K : ℝ) (x y : ℤ) :
    ∀ᵐ w ∂X.law.prod X.law, Links (-(X.physical (e + t) : ℝ)) (t / X.α) (launchSpeed X) (K / X.d)
      {x} {y} univ (copies X w) ↔ w.2 ∈ {ω | Connects X e (e + t) x y K ω} := by
  have := X.prob
  have hd : 0 < X.d := Real.sqrt_pos.2 X.pos
  filter_upwards [Measure.quasiMeasurePreserving_snd (μ := X.law) |>.ae (quiet_ends X e (e + t))]
    with w ⟨hn, h₁, h₂⟩
  constructor
  · intro h v hv hv'
    obtain ⟨p, ⟨hp, -⟩, rfl, rfl, hK⟩ := h x rfl y rfl
    have hr := panel_route (X := X) (ω := w.2) (u := Cell.stored X.N X.B w.1) hn he ht hp
    refine ⟨p.reward, _, piece_open X h₁ h₂ ⟨hv, hv'⟩ ⟨p.word, hr, rfl⟩, ?_⟩
    have := (le_div_iff₀' hd).1 hK
    rw [panel_cost hp] at this
    rwa [add_sub_cancel_left]
  · rintro h _ rfl _ rfl
    obtain ⟨p, hp, h3, h4, h5⟩ := connects_panel hn (Cell.stored X.N X.B w.1) he ht h
    exact ⟨p, ⟨hp, fun _ _ => mem_univ _⟩, h3, h4, (le_div_iff₀' hd).2 h5⟩

/-- The odds of the film are the probabilities of one copy. -/
theorem odds_copy {e t : ℝ} (he : 0 ≤ e) (ht : 0 ≤ t) (K : ℝ) (x y : ℤ) :
    NullMeasurableSet {ω | Connects X e (e + t) x y K ω} X.law ∧
      odds ((X.law.prod X.law).map (copies X)) (-(X.physical (e + t) : ℝ)) (t / X.α)
        (launchSpeed X) (K / X.d) {x} {y} = X.law.real {ω | Connects X e (e + t) x y K ω} := by
  have hr := odds_reads (-(X.physical (e + t) : ℝ)) (t / X.α) (launchSpeed X) (K / X.d) {x} {y}
  refine film_section X hr.1 ?_
  filter_upwards [copies_axis X, links_film X he ht K x y] with w h₁ h₂
  exact (hr.2 _ h₁).trans h₂

end Law

end TetrominoDeposition.Mix.Regain
