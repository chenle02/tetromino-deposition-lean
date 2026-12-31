/-
Le Chen. Proof of `ZeroTails`, step 2: the best reward over a window (a,t], from any profile at the
cut a. It is read from what happens after a, and also from what happens up to t.
-/
module

public import TetrominoDeposition.Mix.ZeroTails.Field
public import TetrominoDeposition.Mix.NoiseTarget
public import TetrominoDeposition.Mix.RedrawRoute

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.ZeroTails

open Graphical

variable {n : Counts} {w : Noise} {a s t u : Time} {x y : ℤ}

/-- The clocks after the cut a, in the same time. -/
def cutClocks (a : Time) (n : Counts) : Counts := fun i u => n i (max u a) - n i a

/-- The noise after the cut a, in the same time. -/
def cutNoise (a : Time) (w : Noise) : Noise := fun i u => w i (max u a) - w i a

lemma cadlag_frozen {E : Type*} [TopologicalSpace E] {f : Time → E} (hf : IsCadlag f) (a : Time) :
    IsCadlag fun u => f (max u a) := by
  constructor
  · intro u
    rcases lt_or_ge u a with h | h
    · have : (fun _ : Time => f a) =ᶠ[𝓝 u] fun u => f (max u a) := by
        filter_upwards [Iio_mem_nhds h] with v hv
        rw [max_eq_right (mem_Iio.mp hv).le]
      exact (continuousAt_const.congr this).continuousWithinAt
    · refine (hf.1 u).congr (fun v hv => ?_) (by rw [max_eq_left h])
      rw [max_eq_left (h.trans (le_of_lt hv))]
  · intro u
    rcases le_or_gt u a with h | h
    · refine ⟨f a,tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with v hv
      rw [max_eq_right ((mem_Iio.mp hv).le.trans h)]
    · obtain ⟨l,hl⟩ := hf.2 u
      refine ⟨l,hl.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT h] with v hv
      rw [max_eq_left hv.1.le]

lemma left_frozen {f : Time → ℝ} (hf : IsCadlag f) (h : a < u) (c : ℝ) :
    leftLim (fun u => f (max u a) - c) u = leftLim f u - c := by
  have := nhdsLT_neBot_of_exists_lt ⟨a,h⟩
  refine leftLim_eq_of_tendsto (((left_tendsto hf u).sub_const c).congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT h] with v hv
  rw [max_eq_left hv.1.le]

lemma left_clocks (hn : regular n) (h : a < u) (i : ℤ) :
    leftLim (cutClocks a n i) u = leftLim (n i) u - n i a := by
  have := nhdsLT_neBot_of_exists_lt ⟨a,h⟩
  have hl := tendsto_leftLim_of_tendsto ((hn i).2.2.1.2 u)
  refine leftLim_eq_of_tendsto (Tendsto.congr' ?_
    ((continuous_of_discreteTopology (f := fun k : ℕ => k - n i a)).tendsto _ |>.comp hl))
  filter_upwards [Ioo_mem_nhdsLT h] with v hv
  simp only [comp_apply, cutClocks]
  rw [max_eq_left hv.1.le]

lemma ring_cut (hn : regular n) (i : ℤ) : ring (cutClocks a n) i u ↔ a < u ∧ ring n i u := by
  rcases le_or_gt u a with h | h
  · refine ⟨fun hr => ?_,fun hr => (hr.1.not_ge h).elim⟩
    have := hr.2
    simp [cutClocks, max_eq_right h] at this
  · have h1 := (hn i).2.1.le_leftLim h
    unfold ring
    rw [left_clocks hn h]
    simp only [cutClocks, max_eq_left h.le]
    constructor
    · rintro ⟨h2,h3⟩
      exact ⟨h,h2,by omega⟩
    · rintro ⟨-,h2,h3⟩
      exact ⟨h2,by omega⟩

lemma cut_regular (hn : regular n) (a : Time) : regular (cutClocks a n) := by
  intro i
  obtain ⟨h1,h2,h3,h4,h5⟩ := hn i
  refine ⟨by simp [cutClocks],fun u v huv => Nat.sub_le_sub_right (h2 (max_le_max_right a huv)) _,
    ?_,fun T => (h4 T).subset fun u hu => ⟨hu.1,((ring_cut hn i).mp hu.2).2⟩,fun u hu => ?_⟩
  · have := cadlag_frozen h3 a
    refine ⟨fun u => ?_,fun u => ?_⟩
    · exact (continuous_of_discreteTopology
        (f := fun k : ℕ => k - n i a)).continuousAt.comp_continuousWithinAt (this.1 u)
    · obtain ⟨l,hl⟩ := this.2 u
      exact ⟨_,((continuous_of_discreteTopology (f := fun k : ℕ => k - n i a)).tendsto l).comp hl⟩
  · obtain ⟨ha,hr⟩ := (ring_cut hn i).mp hu
    obtain ⟨e,o⟩ := h5 u hr
    have := h2.le_leftLim ha
    refine ⟨?_,fun j hj => ?_⟩
    · rw [left_clocks hn ha]
      simp only [cutClocks, max_eq_left ha.le]
      omega
    · rw [left_clocks hn ha, ← o j hj]
      simp only [cutClocks, max_eq_left ha.le]

lemma chain_cut (hn : regular n) {k : ℕ} {A B : Set Time} (hAB : ∀ u ∈ A, a < u → u ∈ B)
    (h : chain (cutClocks a n) s k x A) : chain n (max a s) k x B := by
  induction k generalizing x A B with
  | zero => trivial
  | succ k ih =>
    obtain ⟨u,hu,j,hj,hr,c,hc,h⟩ := h
    obtain ⟨ha,hr⟩ := (ring_cut hn _).mp hr
    exact ⟨u,hAB u hu ha,j,hj,hr,c,hc,ih (A := Ioo s u) (B := Ioo (max a s) u)
      (fun v hv hav => ⟨max_lt hav hv.1,hv.2⟩) h⟩

lemma cut_good (hn : good n) (a : Time) : good (cutClocks a n) := by
  refine ⟨cut_regular hn.1 a,fun s t hst x => ?_⟩
  obtain ⟨k,hk⟩ := hn.2 (max a s) (max a t) (max_le_max_left a hst) x
  exact ⟨k,fun h => hk (chain_cut hn.1 (A := Ioc s t) (B := Ioc (max a s) (max a t))
    (fun u hu ha => ⟨max_lt ha hu.1,hu.2.trans (le_max_right _ _)⟩) h)⟩

lemma cut_cadlag (hw : ∀ i, IsCadlag (w i)) (a : Time) (i : ℤ) : IsCadlag (cutNoise a w i) := by
  have := cadlag_frozen (hw i) a
  exact ⟨fun u => (this.1 u).sub continuousWithinAt_const,fun u => by
    obtain ⟨l,hl⟩ := this.2 u
    exact ⟨_,hl.sub_const _⟩⟩

lemma top_cut (hw : ∀ i, IsCadlag (w i)) {e : Bool} (hat : a ≤ t) (he : e = false → a < t) :
    topValue e (cutNoise a w x) t = topValue e (w x) t - w x a := by
  cases e
  · exact left_frozen (hw x) (he rfl) _
  · simp [topValue, cutNoise, max_eq_left hat]

/-- The paths over (a,t] are those of the clocks and the noise after a. -/
theorem route_window (hn : regular n) (hw : ∀ i, IsCadlag (w i)) {e : Bool} (hat : a ≤ t)
    (he : e = false → a < t) {c : List ℤ} {q : ℝ} :
    NoiseRoute 0 (cutClocks a n) (cutNoise a w) 0 e t x c y q ↔ NoiseRoute 0 n w a e t x c y q := by
  have up {e : Bool} {t v : Time} (h : v ∈ window e a t) : v ∈ window e 0 t := by
    cases e
    · exact ⟨(bot_le (a := a)).trans_lt h.1,h.2⟩
    · exact ⟨(bot_le (a := a)).trans_lt h.1,h.2⟩
  have down {e : Bool} {t v : Time} (h : v ∈ window e 0 t) (ha : a < v) : v ∈ window e a t := by
    cases e
    · exact ⟨ha,h.2⟩
    · exact ⟨ha,h.2⟩
  have low {e : Bool} {t v : Time} (h : v ∈ window e a t) : a < v := by
    cases e
    · exact h.1
    · exact h.1
  constructor
  · intro h
    induction h with
    | @stop e t x no =>
      refine (NoiseRoute.stop fun v hv hr => no v (up hv) ((ring_cut hn _).mpr ⟨low hv,hr⟩)).cast ?_
      rw [top_cut hw hat he]; simp [cutNoise]
    | @step e t x u c rest y q hu hit last hc tail ih =>
      obtain ⟨ha,hr⟩ := (ring_cut hn _).mp hit
      refine (NoiseRoute.step (down hu ha) hr (fun v hv hv' =>
        last v (up hv) ((ring_cut hn _).mpr ⟨low hv,hv'⟩)) hc (ih ha.le fun _ => ha)).cast ?_
      rw [top_cut hw hat he]; simp only [cutNoise, max_eq_left ha.le]; ring
  · intro h
    induction h with
    | @stop e t x no =>
      refine (NoiseRoute.stop fun v hv hr => ?_).cast ?_
      · obtain ⟨ha,hr⟩ := (ring_cut hn _).mp hr
        exact no v (down hv ha) hr
      · rw [top_cut hw hat he]; simp [cutNoise]
    | @step e t x u c rest y q hu hit last hc tail ih =>
      have ha := low hu
      refine (NoiseRoute.step (up hu) ((ring_cut hn _).mpr ⟨ha,hit⟩) (fun v hv hv' => ?_) hc
        (ih ha.le fun _ => ha)).cast ?_
      · obtain ⟨hav,hv'⟩ := (ring_cut hn _).mp hv'
        exact last v (down hv hav) hv'
      · rw [top_cut hw hat he]; simp only [cutNoise, max_eq_left ha.le]; ring

/-- The best reward of a path from the output y at age t down to the cut a, with the profile f
there. -/
def best (n : Counts) (w : Noise) (f : Profile ℝ) (y : ℤ) (a t : Time) : ℝ :=
  sSup ((fun p : List ℤ × ℤ × ℝ => f p.2.1 + p.2.2) '' noiseRoutes 0 n w a t y)

/-- It is attained, and there are finitely many paths. -/
theorem best_greatest (hn : good n) (w : Noise) (f : Profile ℝ) (y : ℤ) (a t : Time) :
    (noiseRoutes 0 n w a t y).Finite ∧
      IsGreatest ((fun p : List ℤ × ℤ × ℝ => f p.2.1 + p.2.2) '' noiseRoutes 0 n w a t y)
        (best n w f y a t) := by
  obtain ⟨v,hv⟩ := value_exists hn 0 w f true a t y
  obtain ⟨h1,h2⟩ := hv.greatest
  refine ⟨h1,?_⟩
  rw [show best n w f y a t = v from h2.csSup_eq]
  exact h2

lemma best_flow (hn : good n) (hw : ∀ i, IsCadlag (w i)) (f : Profile ℝ) (y : ℤ) (hat : a ≤ t) :
    best n w f y a t = noiseFlow 0 (cutClocks a n,cutNoise a w,f) y t := by
  obtain ⟨v,hv⟩ := value_exists (cut_good hn a) 0 (cutNoise a w) f true 0 t y
  rw [hv.flow_eq (cut_regular hn.1 a) (cut_cadlag hw a), ← hv.greatest.2.csSup_eq, best]
  congr 2
  ext p
  exact (route_window hn.1 hw hat (by simp)).symm

section Read

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Counts} {W : Ω → Noise}

/-- The best reward over (a,t] as a random variable. -/
def read (N : Ω → Counts) (W : Ω → Noise) (f : Profile ℝ) (y : ℤ) (a t : Time) (ω : Ω) : ℝ :=
  pastRead 0 f t (fun p u => futureField N W a ω p (min u t)) y

omit [MeasurableSpace Ω] in
theorem read_eq {ω : Ω} (hn : good (N ω)) (hw : ∀ i, IsCadlag (W ω i)) (f : Profile ℝ) (y : ℤ)
    (hat : a ≤ t) : read N W f y a t ω = best (N ω) (W ω) f y a t := by
  rw [best_flow hn hw f y hat, read, pastRead, noiseFlow, noiseFlow]
  have ht (m i : ℕ) (hi : i ≤ m) : tick 0 (mesh 0 t m) i ≤ t := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain rfl := Nat.le_zero.mp hi
      simp
    · exact (Graphical.tick_mono 0 _ hi).trans (Graphical.tick_end bot_le hm).le
  congr 1
  funext m
  refine grid_congr (m := m) (fun x i hi => ?_) (fun x i hi => ?_) m le_rfl y
  · simp only [futureField, joint, min_eq_left (ht m i hi), ite_true, cutClocks]
    rw [Nat.floor_sub_natCast, Nat.floor_natCast]
  · simp [futureField, joint, min_eq_left (ht m i hi), cutNoise]

/-- The events that depend on what happens after a. -/
abbrev Future (N : Ω → Counts) (W : Ω → Noise) (a : Time) : MeasurableSpace Ω :=
  MeasurableSpace.comap (futureField N W a) inferInstance

/-- The events that depend on what happens up to s. -/
abbrev Past (N : Ω → Counts) (W : Ω → Noise) (s : Time) : MeasurableSpace Ω :=
  MeasurableSpace.comap (pastField N W s) inferInstance

/-- The values of a field at the times that the maps pick, less the values at a. -/
def pick (g : Time → Time) (a : Time) (V : Field) : Field := fun p u => V p (g u) - V p a

lemma pick_meas (g : Time → Time) (a : Time) : Measurable (pick g a) := by
  have h (p : ℤ × Bool) (u : Time) : Measurable fun V : Field => V p u :=
    (measurable_pi_apply u).comp (measurable_pi_apply p)
  exact Measurable.of_eval fun p => Measurable.of_eval fun u => (h p (g u)).sub (h p a)

lemma reader_meas (f : Profile ℝ) (y : ℤ) (g : Time → Time) (a t : Time) :
    Measurable fun V : Field => pastRead 0 f t (pick g a V) y :=
  (measurable_pi_apply y).comp ((pastRead_meas 0 f t).comp (pick_meas g a))

omit [MeasurableSpace Ω] in
lemma read_future (f : Profile ℝ) (y : ℤ) (a t : Time) :
    Measurable[Future N W a] (read N W f y a t) := by
  have e : read N W f y a t =
      (fun V : Field => pastRead 0 f t (pick (min · t) a V) y) ∘ futureField N W a := by
    funext ω
    simp only [read, comp_apply]
    congr 1
    funext p u
    simp [pick, futureField]
  rw [e]
  exact (reader_meas f y _ a t).comp (comap_measurable _)

omit [MeasurableSpace Ω] in
lemma read_past (f : Profile ℝ) (y : ℤ) (hat : a ≤ t) (hts : t ≤ s) :
    Measurable[Past N W s] (read N W f y a t) := by
  have e : read N W f y a t =
      (fun V : Field => pastRead 0 f t (pick (fun u => max (min u t) a) a V) y) ∘
        pastField N W s := by
    funext ω
    simp only [read, comp_apply]
    congr 1
    funext p u
    exact window_of_past (hat.trans hts) ω p ((min_le_right u t).trans hts)
  rw [e]
  exact (reader_meas f y _ a t).comp (comap_measurable _)

omit [MeasurableSpace Ω] in
lemma past_mono (hts : t ≤ s) : Past N W t ≤ Past N W s := by
  have h : Measurable fun (V : Field) p u => V p (min u t) := Measurable.of_eval fun p =>
    Measurable.of_eval fun u => (measurable_pi_apply _).comp (measurable_pi_apply p)
  have e : pastField N W t = (fun (V : Field) p u => V p (min u t)) ∘ pastField N W s :=
    funext fun ω => past_of_past hts ω
  exact measurable_iff_comap_le.mp (e ▸ h.comp (comap_measurable (pastField N W s)))

lemma past_le (h : StickyNoise P N W) (s : Time) : Past N W s ≤ ‹MeasurableSpace Ω› :=
  measurable_iff_comap_le.mp (pastField_meas h s)

lemma future_le (h : StickyNoise P N W) (s : Time) : Future N W s ≤ ‹MeasurableSpace Ω› :=
  measurable_iff_comap_le.mp (futureField_meas h s)

/-- Events after s and events up to s are independent. -/
lemma split_mul [IsProbabilityMeasure P] (h : StickyNoise P N W) (s : Time) {A B : Set Ω}
    (hA : MeasurableSet[Future N W s] A) (hB : MeasurableSet[Past N W s] B) :
    P.real (A ∩ B) = P.real A * P.real B := by
  have := (field_indep h s).symm
  rw [IndepFun_iff] at this
  rw [measureReal_def, this A B hA hB, ENNReal.toReal_mul]
  rfl

end Read

end TetrominoDeposition.Mix.ZeroTails
