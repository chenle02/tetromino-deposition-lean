/-
Le Chen. Unit E2 proved: the reader is the only trajectory on good clocks, and from every cut
its value is the largest over the backward paths.
-/
module

public import TetrominoDeposition.Mix.NoiseGrid

@[expose] public section
noncomputable section

open MeasureTheory Function Filter Set
open scoped NNReal Topology

namespace TetrominoDeposition.Mix

open Graphical (Counts Time Profile ring regular good)

variable {r : ℝ} {n : Counts} {w : Noise} {f : Profile ℝ} {s t : Time} {x : ℤ} {y : ℝ}

lemma flow_value (hn : good n) (hw : ∀ i, IsCadlag (w i)) (r : ℝ) (f : Profile ℝ) (t : Time)
    (x : ℤ) : NoiseValue r n w 0 f true t x (noiseFlow r (n, w, f) x t) := by
  obtain ⟨y, hy⟩ := value_exists hn r w f true 0 t x
  rwa [hy.flow_eq hn.1 hw]

/-- The rings of a site do not accumulate, on either side. -/
lemma quiet_right (hn : regular n) (x : ℤ) (t : Time) :
    ∀ᶠ s in 𝓝[>] t, ∀ v ∈ Ioc t s, ¬ ring n x v := by
  have h : Tendsto (n x) (𝓝[>] t) (𝓝 (n x t)) := (hn x).2.2.1.1 t
  rw [nhds_discrete, tendsto_pure] at h
  exact h.mono fun s hs => count_quiet hn hs.symm

lemma quiet_left (hn : regular n) (x : ℤ) (t : Time) :
    ∀ᶠ s in 𝓝[<] t, ∀ v ∈ Ioo s t, ¬ ring n x v := by
  have h := (hn x).2.1.tendsto_leftLim t
  rw [nhds_discrete, tendsto_pure] at h
  filter_upwards [h] with s hs v hv hr
  have h₁ := (hn x).2.1.le_leftLim hv.1
  have h₂ := (hn x).2.1.le_leftLim hv.2
  have := hr.2
  omega

/-- A value moves with the noise when no ring separates the two windows. -/
lemma NoiseValue.move {e e' : Bool} (hv : NoiseValue r n w 0 f e s x y)
    (same : ∀ v, ring n x v → (v ∈ window e 0 s ↔ v ∈ window e' 0 t)) :
    NoiseValue r n w 0 f e' t x (y + (topValue e' (w x) t - topValue e (w x) s)) := by
  cases hv with
  | stop no =>
    convert NoiseValue.stop (r := r) (w := w) (g := f) (n := n) (x := x) (a := 0) (e := e') (t := t)
      fun v hv hr => no v ((same v hr).2 hv) hr using 1
    ring
  | step hu hr hl v child =>
    convert NoiseValue.step ((same _ hr).1 hu) hr
      (fun v hv hr' => hl v ((same v hr').2 hv) hr') v child using 1
    ring

lemma flow_quiet (hn : good n) (hw : ∀ i, IsCadlag (w i)) (hst : s ≤ t)
    (q : ∀ v ∈ Ioc s t, ¬ ring n x v) :
    noiseFlow r (n, w, f) x t = noiseFlow r (n, w, f) x s + (w x t - w x s) := by
  refine ((flow_value hn hw r f s x).move (e' := true) (t := t) fun v hr => ?_).flow_eq hn.1 hw
  exact ⟨fun hv => ⟨hv.1, hv.2.trans hst⟩,
    fun hv => ⟨hv.1, le_of_not_gt fun h => q v ⟨h, hv.2⟩ hr⟩⟩

lemma flow_left (hn : good n) (hw : ∀ i, IsCadlag (w i)) (hy : NoiseValue r n w 0 f false t x y) :
    Tendsto (noiseFlow r (n, w, f) x) (𝓝[<] t) (𝓝 y) := by
  have l : Tendsto (fun s => y + (w x s - leftLim (w x) t)) (𝓝[<] t) (𝓝 y) := by
    simpa using ((left_tendsto (hw x) t).sub_const (leftLim (w x) t)).const_add y
  refine l.congr' ?_
  filter_upwards [quiet_left hn.1 x t, self_mem_nhdsWithin] with s hs hst
  refine ((hy.move (e' := true) (t := s) fun v hr => ?_).flow_eq hn.1 hw).symm
  exact ⟨fun hv => ⟨hv.1, le_of_not_gt fun h => hs v ⟨h, hv.2⟩ hr⟩,
    fun hv => ⟨hv.1, hv.2.trans_lt hst⟩⟩

theorem flow_path (hn : good n) (hw : ∀ i, IsCadlag (w i)) (r : ℝ) (f : Profile ℝ) :
    NoisePath r n w f (noiseFlow r (n, w, f)) := by
  intro x
  refine ⟨?_, ⟨fun t => ?_, fun t => ?_⟩, fun s t hst he => ?_, fun t ht hr => ?_⟩
  · have := (NoiseValue.stop (r := r) (n := n) (w := w) (a := 0) (g := f) (e := true) (t := 0)
      (x := x) fun v hv => (hv.1.not_ge hv.2).elim).flow_eq hn.1 hw
    simpa [topValue] using this
  · have l : Tendsto (fun s => noiseFlow r (n, w, f) x t + (w x s - w x t)) (𝓝[>] t)
        (𝓝 (noiseFlow r (n, w, f) x t)) := by
      have c : Tendsto (w x) (𝓝[>] t) (𝓝 (w x t)) := (hw x).1 t
      simpa using (c.sub_const (w x t)).const_add (noiseFlow r (n, w, f) x t)
    refine l.congr' ?_
    filter_upwards [quiet_right hn.1 x t, self_mem_nhdsWithin] with s hs hts
    exact (flow_quiet hn hw (le_of_lt hts) hs).symm
  · obtain ⟨y, hy⟩ := value_exists hn r w f false 0 t x
    exact ⟨y, flow_left hn hw hy⟩
  · rw [flow_quiet hn hw hst (count_quiet hn.1 he)]
    ring
  · have ne := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
    have left (z : ℤ) : NoiseValue r n w 0 f false t z (leftLim (noiseFlow r (n, w, f) z) t) := by
      obtain ⟨y, hy⟩ := value_exists hn r w f false 0 t z
      rwa [leftLim_eq_of_tendsto (flow_left hn hw hy)]
    have := (NoiseValue.step (e := true) (t := t) (x := x) (u := t) ⟨ht, le_rfl⟩ ⟨ht, hr⟩
      (fun v hv _ => hv.2) (fun c => leftLim (noiseFlow r (n, w, f) (x + c)) t)
      fun c _ => left (x + c)).flow_eq hn.1 hw
    simpa [topValue, sub_eq_add_neg] using this

/-- **Unit E2.** -/
theorem noiseConstruction : NoiseConstruction := by
  intro r
  refine ⟨noiseFlow r, noiseFlow_measurable r, fun n hn w hw f => ⟨flow_path hn hw r f, ?_, ?_⟩⟩
  · intro h p
    funext x t
    have hv := flow_value hn hw r f t x
    rw [show f = fun i => h i 0 from funext fun i => (p i).1.symm] at hv
    have := hv.agrees hn.1 hw p bot_le (by simp)
    rw [show (fun i => h i 0) = f from funext fun i => (p i).1] at this
    exact this.symm
  · intro a t hat x
    obtain ⟨y, hy⟩ := value_exists hn r w (fun i => noiseFlow r (n, w, f) i a) true a t x
    have e : y = noiseFlow r (n, w, f) x t :=
      hy.agrees hn.1 hw (flow_path hn hw r f) hat (by simp)
    rw [← e]
    exact hy.greatest

end TetrominoDeposition.Mix
