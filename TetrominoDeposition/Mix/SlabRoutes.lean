/-
Le Chen. Paths of the sticky layer are cut, joined and carried to another
input that agrees with the first where the path runs.
-/
module

public import TetrominoDeposition.Mix.SlabStepTarget
public import TetrominoDeposition.Mix.NoiseExists

@[expose] public section
noncomputable section

open Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix

open Graphical (Counts Time good ring regular)

variable {d : ℝ} {n n' : Counts} {w w' : Noise} {a b s t u v T : Time} {e : Bool} {x y z : ℤ}
  {c c' : List ℤ} {q q' : ℝ}

lemma NoiseRoute.reward (h : NoiseRoute d n w a e t x c y q) (hq : q = q') :
    NoiseRoute d n w a e t x c y q' := hq ▸ h

lemma before_lt (h : a < t) : before e a t := by cases e <;> simp [before, h, h.le]

lemma before_le (h : before e a t) : a ≤ t := by
  cases e
  · exact (show a < t from h).le
  · exact h

lemma window_before (h : u ∈ window e a t) : before e u t := by cases e <;> exact h.2

lemma window_raise (hu : u ∈ window e a t) (hs : s < u) : u ∈ window e s t := by
  cases e <;> exact ⟨hs,hu.2⟩

lemma window_lower (has : a ≤ s) (hu : u ∈ window e s t) : u ∈ window e a t := by
  cases e <;> exact ⟨has.trans_lt hu.1,hu.2⟩

/-- Paths join at a cut. -/
lemma NoiseRoute.append (h : NoiseRoute d n w s e T x c z q') (hT : before e s T) (has : a ≤ s)
    (h' : NoiseRoute d n w a true s z c' y q) :
    NoiseRoute d n w a e T x (c ++ c') y (q' + q) := by
  induction h with
  | @stop e T x no =>
    rw [List.nil_append]
    cases h' with
    | stop no' =>
      refine (NoiseRoute.stop fun v hv =>
        ((window_split hT has).mp hv).elim (no v) (no' v)).reward ?_
      rw [top_closed]; ring
    | @step _ _ _ u i rest _ q hu hit last hi tail =>
      refine (NoiseRoute.step ((window_split hT has).mpr (Or.inr hu)) hit
        (fun v hv hr => ((window_split hT has).mp hv).elim (fun h => (no v h hr).elim)
          fun h => last v h hr) hi tail).reward ?_
      rw [top_closed]; ring
  | @step e T x u i rest _ q₀ hu hit last hi tail ih =>
    rw [List.cons_append]
    refine (NoiseRoute.step ((window_split hT has).mpr (Or.inl hu)) hit
      (fun v hv hr => ((window_split hT has).mp hv).elim (fun h => last v h hr)
        fun h => h.2.trans (before_window hu).le) hi
      (ih (show s < u from before_window hu) h')).reward ?_
    ring

/-- A path that has no ring above s stays at its site down to s. -/
lemma NoiseRoute.rest_cut (h : NoiseRoute d n w a e t x c y q) (hs : before e s t) (has : a ≤ s)
    (no : ∀ v ∈ window e s t, ¬ ring n x v) :
    NoiseRoute d n w s e t x [] x (topValue e (w x) t - w x s) ∧
      NoiseRoute d n w a true s x c y (q - (topValue e (w x) t - w x s)) := by
  refine ⟨.stop no,?_⟩
  have up : ∀ v ∈ window true a s, v ∈ window e a t := fun v hv =>
    (window_split hs has).2 (Or.inr hv)
  cases h with
  | stop no' =>
    refine (NoiseRoute.stop fun v hv => no' v (up v hv)).reward ?_
    rw [top_closed]; ring
  | @step _ _ _ u i rest _ q hu hit last hi tail =>
    have hu' : u ∈ window true a s :=
      ((window_split hs has).1 hu).elim (fun k => (no u k hit).elim) id
    refine (NoiseRoute.step hu' hit (fun v hv => last v (up v hv))
      hi tail).reward ?_
    rw [top_closed]; ring

/-- Every path is cut at every age. -/
lemma NoiseRoute.cut_at (h : NoiseRoute d n w a e t x c y q) (hs : before e s t) (has : a ≤ s) :
    ∃ (z : ℤ) (c₁ c₂ : List ℤ) (q₁ q₂ : ℝ), c = c₁ ++ c₂ ∧ q = q₁ + q₂ ∧
      NoiseRoute d n w s e t x c₁ z q₁ ∧ NoiseRoute d n w a true s z c₂ y q₂ := by
  induction h with
  | @stop e t x no =>
    have k := (NoiseRoute.stop (r := d) (w := w) no).rest_cut hs has
      fun v hv => no v (window_lower has hv)
    exact ⟨x,[],[],_,_,rfl,(add_sub_cancel _ _).symm,k⟩
  | @step e t x u i rest y q hu hit last hi tail ih =>
    rcases le_or_gt u s with hus | hsu
    · have k := (NoiseRoute.step hu hit last hi tail).rest_cut hs has fun v hv hr =>
        (before_window hv).not_ge ((last v (window_lower has hv) hr).trans hus)
      exact ⟨x,[],_,_,_,rfl,(add_sub_cancel _ _).symm,k⟩
    · obtain ⟨z,c₁,c₂,q₁,q₂,rfl,rfl,h₁,h₂⟩ := ih (show s < u from hsu)
      exact ⟨z,i :: c₁,c₂,_,q₂,rfl,(add_assoc _ _ _).symm,
        .step (window_raise hu hsu) hit (fun v hv => last v (window_lower has hv)) hi h₁,h₂⟩

/-- The noise collected above the age s is the same if the increments are. -/
lemma top_same {f g : Time → ℝ} (hf : IsCadlag f) (hg : IsCadlag g) (hs : before e s t)
    (h : ∀ v, s ≤ v → v ≤ t → f v - f s = g v - g s) :
    topValue e f t - f s = topValue e g t - g s := by
  cases e with
  | true => exact h t hs le_rfl
  | false =>
    have lt : s < t := hs
    have := nhdsLT_neBot_of_exists_lt ⟨s,lt⟩
    refine tendsto_nhds_unique ((left_tendsto hf t).sub_const (f s))
      (((left_tendsto hg t).sub_const (g s)).congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT lt] with v hv
    exact (h v hv.1.le hv.2.le).symm

/-- A path is one of the other input if the two agree at all its ages. -/
lemma NoiseRoute.same (hw : ∀ i, IsCadlag (w i)) (hw' : ∀ i, IsCadlag (w' i))
    (hr : ∀ z v, a < v → v ≤ b → (ring n z v ↔ ring n' z v))
    (hv : ∀ z s t, a ≤ s → s ≤ t → t ≤ b → w z t - w z s = w' z t - w' z s)
    (h : NoiseRoute d n w a e t x c y q) (hb : before e a t) (ht : t ≤ b) :
    NoiseRoute d n' w' a e t x c y q := by
  induction h with
  | @stop e t x no =>
    refine (NoiseRoute.stop fun v h hg => no v h
      ((hr x v (window_bounds h).1 ((window_bounds h).2.trans ht)).2 hg)).reward ?_
    exact (top_same (hw x) (hw' x) hb fun v h₁ h₂ => hv x a v le_rfl h₁ (h₂.trans ht)).symm
  | @step e t x u i rest y q hu hit last hi tail ih =>
    have hu' := window_bounds hu
    refine (NoiseRoute.step hu ((hr x u hu'.1 (hu'.2.trans ht)).1 hit) (fun v h hg => last v h
      ((hr x v (window_bounds h).1 ((window_bounds h).2.trans ht)).2 hg)) hi
      (ih hu'.1 (hu'.2.trans ht))).reward ?_
    rw [top_same (hw x) (hw' x) (window_before hu) fun v h₁ h₂ =>
      hv x u v hu'.1.le h₁ (h₂.trans ht)]

/-- The best reward is attained. -/
lemma layer_spec (hn : good n) (d : ℝ) (w : Noise) (e : Bool) (t : Time) (x : ℤ) :
    (∃ c i, NoiseRoute d n w 0 e t x c i (layerBest d n w e t x)) ∧
      ∀ c i q, NoiseRoute d n w 0 e t x c i q → q ≤ layerBest d n w e t x := by
  obtain ⟨m,hm⟩ := value_exists hn d w (fun _ => 0) e 0 t x
  have h : IsGreatest {q | ∃ (c : List ℤ) (i : ℤ), NoiseRoute d n w 0 e t x c i q} m := by
    obtain ⟨⟨p,hp,hpm⟩,h2⟩ := hm.greatest.2
    refine ⟨⟨p.1,p.2.1,NoiseRoute.reward hp (by simpa using hpm)⟩,?_⟩
    rintro q ⟨c,i,hq⟩
    have := h2 ⟨(c,i,q),hq,rfl⟩
    simpa using this
  have e : layerBest d n w e t x = m := h.csSup_eq
  rw [e]
  exact ⟨h.1,fun c i q hq => h.2 ⟨c,i,hq⟩⟩

/-- A path down to s, continued in the best way. -/
lemma layer_ge (hn : good n) (h : NoiseRoute d n w s e t x c y q) (hb : before e s t) :
    q + layerBest d n w true s y ≤ layerBest d n w e t x := by
  obtain ⟨c',i,h'⟩ := (layer_spec hn d w true s y).1
  exact (layer_spec hn d w e t x).2 _ _ _ (h.append hb (zero_le (a := s)) h')

/-- One step, continued in the best way. -/
lemma layer_step (hn : good n) {i : ℤ} (hu : u ∈ window e 0 t) (hit : ring n x u)
    (last : ∀ v ∈ window e 0 t, ring n x v → v ≤ u) (hi : i = -1 ∨ i = 0 ∨ i = 1) :
    topValue e (w x) t - w x u + (if i = 0 then d else 0) + layerBest d n w false u (x + i) ≤
      layerBest d n w e t x := by
  obtain ⟨c',j,h'⟩ := (layer_spec hn d w false u (x+i)).1
  exact (layer_spec hn d w e t x).2 _ _ _ (.step hu hit last hi h')

lemma layer_zero (hn : good n) (d : ℝ) (w : Noise) (x : ℤ) : layerBest d n w true 0 x = 0 := by
  obtain ⟨c,i,h⟩ := (layer_spec hn d w true 0 x).1
  generalize layerBest d n w true 0 x = m at h
  cases h with
  | stop _ => rw [top_closed, sub_self]
  | step hu => exact absurd (hu.1.trans_le hu.2) (lt_irrefl _)

lemma closed_rest (d : ℝ) (n : Counts) (w : Noise) (t : Time) (x : ℤ) :
    pathRest d n w t x = layerBest d n w true t x := by
  unfold layerBest pathRest
  congr 1
  ext q
  exact exists_comm

/-- A step above a visited point. -/
lemma Visits.step {i : ℤ} (hu : u ∈ window e a t) (hit : ring n x u)
    (last : ∀ v ∈ window e a t, ring n x v → v ≤ u) (hi : i = -1 ∨ i = 0 ∨ i = 1)
    (h : Visits d n w a false u (x + i) c y q v z) :
    Visits d n w a e t x (i :: c) y
      (topValue e (w x) t - w x u + (if i = 0 then d else 0) + q) v z := by
  obtain ⟨c₁,c₂,q₁,q₂,rfl,rfl,h₁,h₂,h₃,h₄⟩ := h
  have hvu : v < u := h₂
  exact ⟨i :: c₁,c₂,_,q₂,rfl,(add_assoc _ _ _).symm,h₁,
    before_lt (hvu.trans_le (window_bounds hu).2),
    .step (window_raise hu hvu) hit (fun r hr => last r (window_lower h₁.le hr)) hi h₃,h₄⟩

/-- A path continued below its cut visits at least the same points. -/
lemma Visits.below (h : Visits d n w s e t x c y q v z) (has : a ≤ s) {y' : ℤ}
    (h' : NoiseRoute d n w a true s y c' y' q') :
    Visits d n w a e t x (c ++ c') y' (q + q') v z := by
  obtain ⟨c₁,c₂,q₁,q₂,rfl,rfl,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨c₁,c₂ ++ c',q₁,q₂ + q',List.append_assoc _ _ _,add_assoc _ _ _,has.trans_lt h₁,h₂,h₃,
    h₄.append h₁.le has h'⟩

/-- A path with a piece added above visits at least the same points. -/
lemma Visits.above {x' : ℤ} (h : Visits d n w a true s x c y q v z) (hs : before e s t)
    (h' : NoiseRoute d n w s e t x' c' x q') :
    Visits d n w a e t x' (c' ++ c) y (q' + q) v z := by
  obtain ⟨c₁,c₂,q₁,q₂,rfl,rfl,h₁,h₂,h₃,h₄⟩ := h
  have hvs : v ≤ s := h₂
  refine ⟨c' ++ c₁,c₂,q' + q₁,q₂,(List.append_assoc _ _ _).symm,(add_assoc _ _ _).symm,h₁,?_,
    h'.append hs hvs h₃,h₄⟩
  cases e
  · exact hvs.trans_lt hs
  · exact hvs.trans hs

end TetrominoDeposition.Mix
