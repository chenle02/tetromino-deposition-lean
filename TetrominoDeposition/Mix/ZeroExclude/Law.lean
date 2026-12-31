/-
Le Chen. From `ZeroStationary` to `ZeroExclusion`, step 1: all realizations of the Brownian model
have one law, and a shift in space and time gives another realization with the shifted paths.
-/
module

public import TetrominoDeposition.Mix.ZeroTails.Reach
public import TetrominoDeposition.Mix.ZeroTails.Moments
public import TetrominoDeposition.Mix.Frac.ScoreLimit

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.ZeroExclude

open Graphical ZeroTails

abbrev Env := Counts × Noise

section Law

variable {S S' : Type*} [MeasurableSpace S] [MeasurableSpace S'] {P : Measure S} {P' : Measure S'}
  [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {N : S → Counts} {W : S → Noise}
  {N' : S' → Counts} {W' : S' → Noise}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure P'] in
/-- Two Brownian motions have one law as processes. -/
lemma brownian_law {X : Time → S → ℝ} {Y : Time → S' → ℝ} (hX : IsBrownianReal X P)
    (hY : IsBrownianReal Y P') (mX : Measurable fun ω t => X t ω)
    (mY : Measurable fun ω t => Y t ω) :
    P.map (fun ω t => X t ω) = P'.map (fun ω t => Y t ω) := by
  have hx : IsProjectiveLimit (P.map fun ω t => X t ω) BrownianReal.projectiveFamily := fun I => by
    rw [Measure.map_map (by fun_prop) mX]
    exact (hX.hasLaw I).map_eq
  have hy : IsProjectiveLimit (P'.map fun ω t => Y t ω) BrownianReal.projectiveFamily := fun I => by
    rw [Measure.map_map (by fun_prop) mY]
    exact (hY.hasLaw I).map_eq
  exact hx.unique hy

/-- All realizations of the clocks and the noise have one law. -/
theorem env_law (h : BrownianClocks P N W) (h' : BrownianClocks P' N' W') :
    IdentDistrib (fun ω => (N ω,W ω)) (fun ω => (N' ω,W' ω)) P P' := by
  refine ⟨(h.1.1.prodMk h.2.1).aemeasurable,(h'.1.1.prodMk h'.2.1).aemeasurable,?_⟩
  have e : P.map W = P'.map W' :=
    (Cell.independent_family h.2.2.2.1 h'.2.2.2.1 (fun i => h.2.1.eval) (fun i => h'.2.1.eval)
      fun i => brownian_law (h.2.2.2.2 i) (h'.2.2.2.2 i) h.2.1.eval h'.2.1.eval).map_eq
  rw [h.2.2.1.map_prod_eq_prod_map_map h.1.1.aemeasurable h.2.1.aemeasurable,
    h'.2.2.1.map_prod_eq_prod_map_map h'.1.1.aemeasurable h'.2.1.aemeasurable,
    Frac.clock_law h.1 h'.1, e]

end Law

/-- The clocks after the time a, seen from the site p. -/
def moveClocks (a : Time) (p : ℤ) (n : Counts) : Counts :=
  fun i u => n (i + p) (a + u) - n (i + p) a

/-- The noise after the time a, seen from the site p. -/
def moveNoise (a : Time) (p : ℤ) (w : Noise) : Noise := fun i u => w (i + p) (a + u) - w (i + p) a

section Paths

variable {n : Counts} {w : Noise} {a s t u : Time} {p x y : ℤ}

lemma cadlag_move {E : Type*} [TopologicalSpace E] {f : Time → E} (hf : IsCadlag f) (a : Time) :
    IsCadlag fun u => f (a + u) := by
  constructor
  · intro u
    refine (hf.1 (a + u)).comp (by fun_prop) fun v (hv : u < v) => ?_
    exact (add_lt_add_iff_left a).mpr hv
  · intro u
    obtain ⟨l,hl⟩ := hf.2 (a + u)
    refine ⟨l,hl.comp (tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩)⟩
    · exact ((continuous_const.add continuous_id).tendsto u).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with v (hv : v < u)
      exact (add_lt_add_iff_left a).mpr hv

lemma left_move {f : Time → ℝ} (hf : IsCadlag f) (h : 0 < u) (a : Time) (c : ℝ) :
    leftLim (fun u => f (a + u) - c) u = leftLim f (a + u) - c := by
  have := nhdsLT_neBot_of_exists_lt ⟨0,h⟩
  refine leftLim_eq_of_tendsto (((left_tendsto hf (a + u)).comp
    (tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩)).sub_const c)
  · exact ((continuous_const.add continuous_id).tendsto u).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with v (hv : v < u)
    exact (add_lt_add_iff_left a).mpr hv

lemma left_count (hn : regular n) (h : 0 < u) (a : Time) (i : ℤ) :
    leftLim (moveClocks a p n i) u = leftLim (n (i + p)) (a + u) - n (i + p) a := by
  have := nhdsLT_neBot_of_exists_lt ⟨0,h⟩
  have hl := tendsto_leftLim_of_tendsto ((hn (i + p)).2.2.1.2 (a + u))
  have hm : Tendsto (fun v => a + v) (𝓝[<] u) (𝓝[<] (a + u)) := tendsto_nhdsWithin_iff.mpr
    ⟨((continuous_const.add continuous_id).tendsto u).mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with v (hv : v < u)
      exact (add_lt_add_iff_left a).mpr hv⟩
  exact leftLim_eq_of_tendsto (((continuous_of_discreteTopology
    (f := fun k : ℕ => k - n (i+p) a)).tendsto _).comp (hl.comp hm))

lemma ring_move (hn : regular n) (a : Time) (p i : ℤ) :
    ring (moveClocks a p n) i u ↔ 0 < u ∧ ring n (i + p) (a + u) := by
  rcases eq_or_lt_of_le (bot_le (a := u)) with h | h
  · have h' : u = 0 := h.symm
    subst h'
    exact ⟨fun hr => (lt_irrefl _ hr.1).elim,fun hr => (lt_irrefl _ hr.1).elim⟩
  have h0 : 0 < u := h
  have hau : a < a + u := lt_add_of_pos_right a h0
  have h1 := (hn (i + p)).2.1.le_leftLim hau
  unfold ring
  rw [left_count hn h0]
  simp only [moveClocks]
  constructor
  · rintro ⟨-,h3⟩
    exact ⟨h0,bot_le.trans_lt hau,by omega⟩
  · rintro ⟨-,-,h3⟩
    exact ⟨h0,by omega⟩

lemma top_move (hw : ∀ i, IsCadlag (w i)) {e : Bool} (he : e = false → 0 < t) :
    topValue e (moveNoise a p w x) t = topValue e (w (x + p)) (a + t) - w (x + p) a := by
  cases e
  · exact left_move (hw _) (he rfl) a _
  · rfl

lemma window_move {e : Bool} : u ∈ window e s t ↔ a + u ∈ window e (a + s) (a + t) := by
  cases e <;> simp [window]

lemma window_from {e : Bool} (h : u ∈ window e (a + s) (a + t)) : ∃ v, u = a + v := by
  have : a + s < u := by cases e <;> exact h.1
  exact ⟨u - a,(add_tsub_cancel_of_le (le_self_add.trans this.le)).symm⟩

/-- The paths of the shifted realization are the shifted paths. -/
theorem route_move (hn : regular n) (hw : ∀ i, IsCadlag (w i)) (a s : Time) (p : ℤ) {e : Bool}
    {t : Time} {x y : ℤ} {c : List ℤ} {q : ℝ}
    (h : NoiseRoute 0 (moveClocks a p n) (moveNoise a p w) s e t x c y q) (he : e = false → 0 < t) :
    NoiseRoute 0 n w (a + s) e (a + t) (x + p) c (y + p) q := by
  induction h with
  | @stop e t x no =>
    refine (NoiseRoute.stop fun v hv hr => ?_).cast ?_
    · obtain ⟨v,rfl⟩ := window_from hv
      have hv' := window_move.mpr hv
      exact no v hv' ((ring_move hn a p x).mpr ⟨bot_le.trans_lt (by cases e <;> exact hv'.1),hr⟩)
    · rw [top_move hw he]
      simp only [moveNoise]
      ring
  | @step e t x u c rest y q hu hit last hc tail ih =>
    obtain ⟨h0,hr⟩ := (ring_move hn a p x).mp hit
    have ih' := ih fun _ => h0
    rw [add_right_comm] at ih'
    refine (NoiseRoute.step (window_move.mp hu) hr (fun v hv hr' => ?_) hc ih').cast ?_
    · obtain ⟨v,rfl⟩ := window_from hv
      have hv' := window_move.mpr hv
      exact (add_le_add_iff_left a).mpr (last v hv'
        ((ring_move hn a p x).mpr ⟨bot_le.trans_lt (by cases e <;> exact hv'.1),hr'⟩))
    · rw [top_move hw he]
      simp only [moveNoise]
      ring

theorem route_back (hn : regular n) (hw : ∀ i, IsCadlag (w i)) (a s : Time) (p : ℤ) {e : Bool}
    {t' : Time} {x' y' : ℤ} {c : List ℤ} {q : ℝ} (h : NoiseRoute 0 n w (a + s) e t' x' c y' q) :
    ∀ t x, t' = a + t → x' = x + p → (e = false → 0 < t) →
      NoiseRoute 0 (moveClocks a p n) (moveNoise a p w) s e t x c (y' - p) q := by
  induction h with
  | @stop e t' x' no =>
    rintro t x rfl rfl he
    rw [add_sub_cancel_right]
    refine (NoiseRoute.stop fun v hv hr =>
      no _ (window_move.mp hv) ((ring_move hn a p x).mp hr).2).cast ?_
    rw [top_move hw he]
    simp only [moveNoise]
    ring
  | @step e t' x' u' c rest y q hu hit last hc tail ih =>
    rintro t x rfl rfl he
    obtain ⟨u,rfl⟩ := window_from hu
    have hu' := window_move.mpr hu
    have h0 : 0 < u := bot_le.trans_lt (by cases e <;> exact hu'.1)
    refine (NoiseRoute.step hu' ((ring_move hn a p x).mpr ⟨h0,hit⟩) (fun v hv hr => ?_) hc
      (ih u (x + c) rfl (by ring) fun _ => h0)).cast ?_
    · exact (add_le_add_iff_left a).mp (last _ (window_move.mp hv) ((ring_move hn a p x).mp hr).2)
    · rw [top_move hw he]
      simp only [moveNoise]
      ring

/-- Paths between two sites, after the shift. -/
theorem hop_move (hn : regular n) (hw : ∀ i, IsCadlag (w i)) (a s t : Time) (p x y : ℤ) (q : ℝ) :
    Hop (moveClocks a p n) (moveNoise a p w) s t y x q ↔
      Hop n w (a + s) (a + t) (y + p) (x + p) q := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨c,route_move hn hw a s p h (by simp)⟩
  · rintro ⟨c,h⟩
    have := route_back hn hw a s p h t y rfl rfl (by simp)
    rw [add_sub_cancel_right] at this
    exact ⟨c,this⟩

end Paths

section Shift

variable {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P] {N : S → Counts}
  {W : S → Noise}

omit [IsProbabilityMeasure P] in
/-- The shifted clocks and noise are again a realization of the model. -/
theorem move_clocks (h : BrownianClocks P N W) (a : Time) (p : ℤ) :
    BrownianClocks P (fun ω => moveClocks a p (N ω)) (fun ω => moveNoise a p (W ω)) := by
  obtain ⟨⟨mN,path,ind,inc,law⟩,mW,hi,sites,brown⟩ := h
  have ev {E : Type} [MeasurableSpace E] (i : ℤ) (u : Time) :
      Measurable fun v : ℤ → Time → E => v i u :=
    (measurable_pi_apply u).comp (measurable_pi_apply i)
  have cN : Measurable (moveClocks a p) := Measurable.of_eval fun i => Measurable.of_eval fun u =>
    (ev _ _).sub (ev _ _)
  have cW : Measurable (moveNoise a p) := Measurable.of_eval fun i => Measurable.of_eval fun u =>
    (ev _ _).sub (ev _ _)
  have sub (i : ℤ) {s t : Time} (hst : s ≤ t) : (fun ω => N ω (i+p) (a+t) - N ω (i+p) (a+s)) =ᵐ[P]
      fun ω => moveClocks a p (N ω) i t - moveClocks a p (N ω) i s := by
    filter_upwards [path] with ω hω
    have h1 := (hω (i+p)).2.1 (le_self_add : a ≤ a + s)
    have h2 := (hω (i+p)).2.1 ((add_le_add_iff_left a).mpr hst)
    simp only [moveClocks]
    omega
  refine ⟨⟨cN.comp mN,?_,?_,?_,?_⟩,cW.comp mW,hi.comp cN cW,?_,fun i => ?_⟩
  · filter_upwards [path] with ω hω i
    refine ⟨by simp [moveClocks],fun u v huv => ?_,?_⟩
    · exact Nat.sub_le_sub_right ((hω _).2.1 ((add_le_add_iff_left a).mpr huv)) _
    · exact (cadlag_move (hω (i+p)).2.2 a).continuous_comp
        (continuous_of_discreteTopology (f := fun k : ℕ => k - N ω (i+p) a))
  · exact (ind.precomp (g := fun i => i + p) (add_left_injective p)).comp
      (fun _ (v : Time → ℕ) u => v (a + u) - v a) fun _ => Measurable.of_eval fun u =>
        (measurable_pi_apply _).sub (measurable_pi_apply _)
  · intro i m τ hτ
    exact (inc (i+p) m (fun j => a + τ j) (fun _ _ h => (add_le_add_iff_left a).mpr (hτ h))).congr
      fun j => sub i (hτ (Fin.castSucc_le_succ j))
  · intro i s t hst
    have := law (i+p) (a+s) (a+t) ((add_le_add_iff_left a).mpr hst)
    rw [add_tsub_add_eq_tsub_left] at this
    exact this.congr (sub i hst).symm
  · exact (sites.precomp (g := fun i => i + p) (add_left_injective p)).comp
      (fun _ (v : Time → ℝ) u => v (a + u) - v a) fun _ => Measurable.of_eval fun u =>
        (measurable_pi_apply _).sub (measurable_pi_apply _)
  · exact (brown (i+p)).shift a

end Shift

end TetrominoDeposition.Mix.ZeroExclude
