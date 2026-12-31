/-
Le Chen. T:no-spatial-limit, Chapter 12. Use the actual colours of the marked clocks. In
particular, absence of E at the specified sites is independent of the full vector of S counts
there.
-/
module

public import TetrominoDeposition.Mix.NoSpatialLimitTarget
public import TetrominoDeposition.Cell.StreamsClosure
import TetrominoDeposition.Graphical.Arrivals
import Mathlib.Probability.Distributions.Poisson.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.SpatialLimit

open Graphical (Time Counts regular arrival arrival_spec arrival_horizon)
open Cell (Bits stream intensity fraction independentStreams)

/-- With no E launch at i the height depends only on its own clock. Read the last
arrival by index, using discreteness of the count to identify the left height. -/
lemma quietHeight {n : Counts} {b : Bits} {H : ℤ → Time → ℝ} {i : ℤ} {t : Time}
    (hn : regular n) (hp : LinePath n b 0 H) (he : stream true n b i t = 0) :
    H i t = (stream false n b i t : ℝ) := by
  have quiet (k : ℕ) (hk : k < n i t) : b (i,k) = false := by
    have h : ((Finset.range (n i t)).filter (fun j => b (i, j) = true)).card = 0 := by
      simpa only [stream, Cell.splitAt, Cell.splitCount, Cell.hits, ite_true, zero_add] using he
    rw [Finset.card_eq_zero] at h
    by_contra! e
    have hj : k ∈ (Finset.range (n i t)).filter (fun j => b (i,j) = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, by simpa using e⟩
    rw [h] at hj
    exact Finset.notMem_empty _ hj
  obtain ⟨h0, -, same, update⟩ := hp i
  have aux (k : ℕ) : ∀ u, n i u = k → k ≤ n i t → H i u = (k : ℝ) := by
    induction k with
    | zero =>
      intro u hu _
      rw [← same 0 u zero_le ((hn i).1.trans hu.symm), h0, zero_mul, Nat.cast_zero]
    | succ k ih =>
      intro u hu hk
      let r := arrival n i u k
      obtain ⟨hr, hl⟩ := arrival_spec hn (show k < n i u by omega)
      have hr' : n i r = k + 1 := ((hn i).2.2.2.2 r hr).1.trans (congrArg (· + 1) hl)
      have hs : H i r = H i u := same r u (arrival_horizon _ _ _ _) (hr'.trans hu.symm)
      have hl' : leftLim (n i) r = k := hl
      have hnb := nhdsLT_neBot_of_exists_lt ⟨0, hr.1⟩
      have hlc := (hn i).2.1.tendsto_leftLim r
      rw [hl', nhds_discrete, tendsto_pure] at hlc
      have hlh : leftLim (H i) r = (k : ℝ) := by
        apply leftLim_eq_of_tendsto
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hlc] with s h using (ih s h (by omega)).symm
      rw [← hs, update r hr.1 hr.2, hl', quiet k hk, hlh]
      simp [realUpdate]
  have hs := (Cell.decomposition n hn b).1 i t
  rw [he, zero_add] at hs
  rw [hs]
  exact aux _ t rfl le_rfl

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits} {k : ℕ}

private lemma readLaw (hc : MarkedClocks α P N B) (e : Bool) (i : ℤ) (t : Time) :
    HasLaw (fun ω => stream e (N ω) (B ω) i t) (poissonMeasure (intensity α e * t)) P := by
  obtain ⟨-, -, -, h, reg, -⟩ := independentStreams.2 α Ω P N B hc
  have l := h (i,e) 0 t zero_le
  rw [tsub_zero] at l
  refine l.congr ?_
  filter_upwards [reg] with ω hω
  rw [(hω.2 e i).1, Nat.sub_zero]

/-- Reading at a deterministic injection keeps a product law, even for the empty list. -/
private lemma vectorLaw (hc : MarkedClocks α P N B) (e : Bool) (i : Fin k ↪ ℤ) (t : Time)
    {V : Type*} [MeasurableSpace V] (g : ℕ → V) :
    P.map (fun ω j => g (stream e (N ω) (B ω) (i j) t)) =
      Measure.pi fun _ : Fin k => (poissonMeasure (intensity α e * t)).map g := by
  obtain ⟨hm, hi, -⟩ := independentStreams.2 α Ω P N B hc
  have hj : Injective (fun j => (i j, e)) := fun _ _ h => i.injective (congrArg Prod.fst h)
  have mg : Measurable g := measurable_from_nat
  have he := (hi.precomp hj).comp (fun _ z => g (z t)) (fun _ => mg.comp (measurable_pi_apply t))
  have hm' (j) : Measurable (fun ω => stream e (N ω) (B ω) (i j) t) := (hm (i j,e)).eval
  refine (he.map_fun_eq_pi_map fun j => (mg.comp (hm' j)).aemeasurable).trans ?_
  congr 1
  funext j
  rw [← (readLaw hc e (i j) t).map_eq, Measure.map_map mg (hm' j)]

/-- Probability that none of k given sites has an E launch by physical time t. -/
def quietMass (α : unitInterval) (t : Time) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-((α : ℝ) * t))) ^ k

/-- The no-E part of the height law dominates the scaled product of S counts.
The map f can include any common centring and scaling. -/
lemma domination {H : Ω → ℤ → Time → ℝ} (hc : MarkedClocks α P N B)
    (hp : LineHeights P N B 0 H) (i : Fin k ↪ ℤ) (t : Time)
    (f : ℝ → ℝ) {G : Set (Fin k → ℝ)} (hG : MeasurableSet G) :
    quietMass α t k *
      (Measure.pi fun _ : Fin k =>
        (poissonMeasure ((1 - fraction α) * t)).map (fun z : ℕ => f z)) G ≤
      P {ω | (fun j => f (H ω (i j) t)) ∈ G} := by
  obtain ⟨hm, hi, -, -, reg, -⟩ := independentStreams.2 α Ω P N B hc
  let E := fun ω j => stream true (N ω) (B ω) (i j) t
  let W := fun ω j => f (stream false (N ω) (B ω) (i j) t)
  have mf : Measurable (fun z : ℕ => f z) := measurable_from_nat
  have me : Measurable E := Measurable.of_eval fun j => (hm (i j,true)).eval
  have mw : Measurable W := Measurable.of_eval fun j => mf.comp (hm (i j,false)).eval
  have hw : IndepFun E W P := by
    let A : Set (ℤ × Bool) := {p | p.2 = true}
    have h := hi.indepFun_set A Aᶜ disjoint_compl_right hm
    exact h.comp (φ := fun z j => z ⟨(i j,true),rfl⟩ t)
      (ψ := fun z j => f (z ⟨(i j,false),by simp [A]⟩ t))
      (Measurable.of_eval fun j => (measurable_pi_apply t).comp
        (measurable_pi_apply (⟨(i j,true),rfl⟩ : A)))
      (Measurable.of_eval fun j => mf.comp ((measurable_pi_apply t).comp
        (measurable_pi_apply (⟨(i j,false),by simp [A]⟩ : ↥(Aᶜ : Set (ℤ × Bool))))))
  have e : P (E ⁻¹' {0}) = quietMass α t k := by
    have h : P.map E = Measure.pi fun _ : Fin k => poissonMeasure (fraction α * t) := by
      simpa only [E, id_eq, intensity, ite_true, Measure.map_id] using vectorLaw hc true i t id
    rw [← Measure.map_apply me (measurableSet_singleton _), h, Measure.pi_singleton]
    simp [quietMass, poissonMeasure_singleton]
    rfl
  have w : P.map W = Measure.pi fun _ : Fin k =>
      (poissonMeasure ((1 - fraction α) * t)).map (fun z : ℕ => f z) :=
    vectorLaw hc false i t (fun z : ℕ => f z)
  rw [← e, ← w, Measure.map_apply mw hG,
    ← hw.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _) hG]
  apply measure_mono_ae
  filter_upwards [reg, hp.2] with ω hω hh
  rintro ⟨(h0 : E ω = 0), (hs : W ω ∈ G)⟩
  have heq : (fun j => f (H ω (i j) t)) = W ω := by
    funext j
    exact congrArg f (quietHeight hω.1 hh (congrFun h0 j))
  change (fun j => f (H ω (i j) t)) ∈ G
  rwa [heq]

end

end TetrominoDeposition.Mix.SpatialLimit
