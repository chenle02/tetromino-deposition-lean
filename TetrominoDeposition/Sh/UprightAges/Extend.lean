/-
Le Chen. T:sh-order, I16. Independent clocks before the time zero of given clocks: up to
the time a the first record runs, and after it the second one. The later clocks of the joined
record are the second record itself, not only in law.
-/
module

public import TetrominoDeposition.Sh.Twin.Split
public import TetrominoDeposition.Mix.Spread.Shift

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace TetrominoDeposition.Sh.Upright.Age

open Graphical Cell

/-- The clocks n up to the time a, and the clocks m from there on. -/
def join (a : Time) (z : Counts × Counts) : Counts := fun i t => z.1 i (min t a) + z.2 i (t - a)

lemma join_measurable (a : Time) : Measurable (join a) := by unfold join; fun_prop

lemma join_later {m : Counts} (hm : ∀ i, m i 0 = 0) (a : Time) (n : Counts) :
    laterCounts a (join a (n, m)) = m := by
  funext i t
  simp [laterCounts, join, hm]

lemma min_right (a t : Time) : Tendsto (fun s : Time => min s a) (𝓝[>] t) (𝓝[≥] (min t a)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact ((continuous_id.min continuous_const).tendsto t).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs using min_le_min_right a (le_of_lt hs)

lemma sub_right (a t : Time) : Tendsto (fun s : Time => s - a) (𝓝[>] t) (𝓝[≥] (t - a)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact ((continuous_id.sub continuous_const).tendsto t).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have h : t ≤ s := le_of_lt hs
    exact Set.mem_Ici.2 (tsub_le_tsub_right h a)

/-- The three properties of the paths in `Clocks`. -/
def Path (n : Counts) : Prop := ∀ i, n i 0 = 0 ∧ Monotone (n i) ∧ IsCadlag (n i)

lemma join_path {n m : Counts} (hn : Path n) (hm : Path m) (a : Time) : Path (join a (n, m)) := by
  intro i
  have mono : Monotone (join a (n, m) i) := fun s t h =>
    Nat.add_le_add ((hn i).2.1 (min_le_min_right a h)) ((hm i).2.1 (tsub_le_tsub_right h a))
  refine ⟨by simp [join, (hn i).1, (hm i).1], mono, fun t => ?_,
    fun t => ⟨_, mono.tendsto_nhdsLT t⟩⟩
  have right {k : Counts} (h : Path k) (t : Time) : Tendsto (k i) (𝓝[≥] t) (𝓝 (k i t)) :=
    continuousWithinAt_Ioi_iff_Ici.1 ((h i).2.2.isRightContinuous t)
  exact ((right hn _).comp (min_right a t)).add ((right hm _).comp (sub_right a t))

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {N : Ω → Counts}
  {N' : Ω' → Counts}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
/-- Counts with the law of clocks and with their paths are clocks. The proof is that of
`Mix.Spread.clocks_transfer`, which asks for more of the paths. -/
lemma clocks_of_law (h : Clocks P N) (hm : Measurable N') (hr : ∀ᵐ ω ∂Q, Path (N' ω))
    (e : Q.map N' = P.map N) : Clocks Q N' := by
  obtain ⟨h1, -, h3, h4, h5⟩ := h
  have ev (a : ℤ) (t : Time) : Measurable fun n : Counts => n a t :=
    (measurable_pi_apply t).comp (measurable_pi_apply a)
  refine ⟨hm, hr, Mix.Spread.indep_transfer (F := fun a (n : Counts) => n a)
    (fun a => measurable_pi_apply a) h1 hm e h3, fun a n t ht => ?_, fun a s t hst => ⟨?_, ?_⟩⟩
  · exact Mix.Spread.indep_transfer
      (F := fun (i : Fin n) (c : Counts) => c a (t i.succ) - c a (t i.castSucc))
      (fun i => (ev a _).sub (ev a _)) h1 hm e (h4 a n t ht)
  · exact (((ev a t).sub (ev a s)).comp hm).aemeasurable
  · have hd : Measurable fun c : Counts => c a t - c a s := (ev a t).sub (ev a s)
    have h6 := (h5 a s t hst).map_eq
    change Q.map ((fun c : Counts => c a t - c a s) ∘ N') = _
    rw [← Measure.map_map hd hm, e, Measure.map_map hd h1]
    exact h6

/-- **The extension.** The joined record of two independent copies is again clocks. -/
theorem join_clocks (hN : Clocks P N) (a : Time) :
    Clocks (P.prod P) fun p => join a (N p.1, N p.2) := by
  let cut : Counts → Counts := fun n i t => n i (min t a)
  have mc : Measurable cut := by unfold cut; fun_prop
  have ml : Measurable (laterCounts a) := Twin.laterCounts_meas a
  have mcN : Measurable fun ω => cut (N ω) := mc.comp hN.1
  have mlN : Measurable fun ω => laterCounts a (N ω) := ml.comp hN.1
  have mj := join_measurable a
  have hj : Measurable fun p : Ω × Ω => join a (N p.1, N p.2) :=
    mj.comp ((hN.1.comp measurable_fst).prodMk (hN.1.comp measurable_snd))
  refine clocks_of_law hN hj ?_ ?_
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hN.2.1,
      Measure.quasiMeasurePreserving_snd.ae hN.2.1] with p h1 h2 using join_path h1 h2 a
  · obtain ⟨law, ind⟩ := Twin.restart hN a
    have ind' : IndepFun (fun ω => cut (N ω)) (fun ω => laterCounts a (N ω)) P :=
      (ind.comp measurable_id measurable_fst).symm
    have pr := ind'.map_prod_eq_prod_map_map mcN.aemeasurable mlN.aemeasurable
    have e : (fun p : Ω × Ω => join a (N p.1, N p.2)) =
        join a ∘ Prod.map (fun ω => cut (N ω)) N := by
      funext p i t
      simp [join, cut]
    rw [e, ← Measure.map_map mj (mcN.prodMap hN.1),
      ← Measure.map_prod_map _ _ mcN hN.1, ← law]
    refine (congrArg (Measure.map (join a)) pr.symm).trans ?_
    rw [law, Measure.map_map mj (mcN.prodMk mlN)]
    refine Measure.map_congr (hN.2.1.mono fun ω h => ?_)
    funext i t
    rcases le_total t a with ht | ht
    · simp [join, cut, laterCounts, ht, tsub_eq_zero_of_le ht]
    · simp [join, cut, laterCounts, ht, add_tsub_cancel_of_le ht,
        Nat.add_sub_of_le ((h i).2.1 ht)]

end TetrominoDeposition.Sh.Upright.Age
