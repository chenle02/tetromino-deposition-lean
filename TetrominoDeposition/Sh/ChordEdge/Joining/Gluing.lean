/-
Le Chen. P:sh-chord B2. Gluing levels that pass moving-centre tests. Adapted from
Cell/Edge/JoinFilm. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Joining.Transitions

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Joining

open Graphical Cell

open Link.MarkReplace
open Edge (meas_dep meas_dep_set mp_integral mp_lintegral slice_bound)

lemma probe_early_iff {f : Film} (hf : readyFilm f) (t : Time) (x y q : ℤ) :
    probe (initialWindow t) x y q (tape (early t f)) ↔
      (q : WithBot ℤ) ≤ passage (frames f) f.val.2 0 t x y := by
  simpa only [excerpt,late_zero,zero_add] using probe_excerpt hf 0 t x y q

lemma probe_roll_early {f : Film} (hf : readyFilm f) (t : Time) (k x y q : ℤ) :
    probe (initialWindow t) (x+k) (y+k) q (tape (early t (roll k f))) ↔
      probe (initialWindow t) x y q (tape (early t f)) := by
  simpa only [excerpt,late_zero,roll_early] using shift_probe hf 0 t k x y q

variable {μ : Measure Mark} {ρ : Measure Film} [IsProbabilityMeasure ρ]

lemma tot_mono (pl : Plan) {j k : ℕ} (h : j ≤ k) : pl.tot j ≤ pl.tot k :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

/-- For a fixed plan, outside a set of small mass, a ready film carries a path
from x at time 0 to 0 at time τ + tot I whose weight falls short of
tot I · v0 + q₀ by at most Cs. The tests use the prescribed centres a i. -/
theorem film_join (hc : Inputs μ ρ frames labels) (pl : Plan)
    (hch : ∀ i b, Measurable ((pl.kit i).ch b)) (hwt : ∀ i b, Measurable ((pl.kit i).wt b))
    (I : ℕ)
    (hG : ∀ i < I, ∀ b, pastLaw ρ (pl.kit i).l ((pl.kit i).goodSet b)ᶜ = 0)
    {c : ℕ → ℝ≥0∞}
    (hS : ∀ i < I, ∀ b,
      ∫⁻ G, ENNReal.ofReal ((pl.kit i).sf pl.v0 b (early (pl.kit i).l G)) ∂ρ ≤ c i)
    (a θ : ℕ → ℝ) (ε : ℕ → ℝ≥0∞)
    (hstep : ∀ i < I, ∀ d : ℤ, |(d : ℝ) - a i| ≤ θ i →
      ρ {g | θ (i + 1) < |(d : ℝ) - a (i+1) -
        ((pl.kit i).blk pl.v0 (pl.typ i d) (pl.nn i) 0 0 g).1|} ≤ ε i)
    (hx : |(pl.x : ℝ) - a 0| ≤ θ 0) (τ : Time) (q₀ : ℤ) {εF : ℝ≥0∞}
    (hfin : ∀ d : ℤ, |(d : ℝ) - a I| ≤ θ I →
      ρ {f | ¬ probe (initialWindow τ) d 0 q₀ (tape (early τ f))} ≤ εF)
    {Cs : ℝ≥0∞} (hCs : Cs ≠ 0) (hCs' : Cs ≠ ⊤) :
    ∃ Bad : Set Film,
      ρ Bad ≤ ∑ i ∈ range I, ε i + εF + (∑ i ∈ range I, (pl.nn i : ℝ≥0∞) * c i) / Cs ∧
      ∀ f, readyFilm f → f ∉ Bad → ∃ q : ℤ,
        (q : WithBot ℤ) ≤ passage (frames f) f.val.2 0 (τ + pl.tot I) pl.x 0 ∧
        (pl.tot I : ℝ) * pl.v0 - Cs.toReal + q₀ ≤ q := by
  have hm := pc_meas pl hch hwt I 0
  -- the four bad sets
  set B1 : Set Film := {f | ¬ pl.pcGood I τ f}
  set B2 : Set Film := {f | Cs ≤ ENNReal.ofReal (pl.pc I τ f).2}
  set E : ℕ → Set Film := fun i => {g | |(pl.x : ℝ) - a i - (pl.pc i 0 (late (pl.dur i) g)).1| ≤ θ i ∧
    θ (i + 1) < |(pl.x : ℝ) - a (i+1) - (pl.pc (i + 1) 0 g).1|}
  set B3 : ℕ → Set Film := fun i => late τ ⁻¹' (late (pl.tot I - pl.tot (i + 1)) ⁻¹' E i)
  set Ψ : Film → Film × Film := fun f =>
    (late τ f, roll (-(pl.pc I 0 (late τ f)).1) (early τ f))
  set SF : Set (Film × Film) := {p | |(pl.x : ℝ) - a I - (pl.pc I 0 p.1).1| ≤ θ I ∧
    ¬ probe (initialWindow τ) (pl.x - (pl.pc I 0 p.1).1) 0 q₀ (tape p.2)}
  have hΨ : MeasurePreserving Ψ ρ (ρ.prod (pastLaw ρ τ)) :=
    skew_mp hc τ (K := fun G => -(pl.pc I 0 G).1)
      ((measurable_of_countable (fun z : ℤ => -z)).comp hm.1)
  refine ⟨B1 ∪ B2 ∪ (⋃ i ∈ range I, B3 i) ∪ Ψ ⁻¹' SF, ?_, ?_⟩
  · -- the mass of the bad sets
    have h1 : ρ B1 = 0 := by
      have e : B1 = late τ ⁻¹' {G | ¬ pl.pcGood I 0 G} := by
        ext f
        simp only [B1, Set.mem_ofPred_eq, Set.mem_preimage]
        rw [pcGood_late pl I τ 0 f, add_zero]
      rw [e, (late_mp hc τ).measure_preimage (show MeasurableSet {G | ¬ pl.pcGood I 0 G} from
        hm.2.2.compl).nullMeasurableSet]
      exact pc_good pl hc hch hwt I hG
    have h2 : ρ B2 ≤ (∑ i ∈ range I, (pl.nn i : ℝ≥0∞) * c i) / Cs := by
      have e : ∀ f, (pl.pc I τ f).2 = (pl.pc I 0 (late τ f)).2 := fun f => by
        rw [pc_late pl I τ 0 f, add_zero]
      have hmeas : Measurable fun f => ENNReal.ofReal (pl.pc I τ f).2 := by
        simp only [e]
        exact ENNReal.measurable_ofReal.comp (hm.2.1.comp (late_meas τ))
      refine (meas_ge_le_lintegral_div hmeas.aemeasurable hCs hCs').trans ?_
      gcongr
      simp only [e]
      rw [mp_lintegral (late_mp hc τ) (g := fun G => ENNReal.ofReal (pl.pc I 0 G).2)
        (ENNReal.measurable_ofReal.comp hm.2.1)]
      exact pc_sf pl hc hch hwt I hS
    have h3 : ∀ i ∈ range I, ρ (B3 i) ≤ ε i := by
      intro i hi
      have hiI : i < I := Finset.mem_range.mp hi
      have hEm : MeasurableSet (E i) := by
        have m1 := pc_meas pl hch hwt i 0
        have m2 := pc_meas pl hch hwt (i + 1) 0
        refine (measurableSet_le (continuous_abs.measurable.comp (measurable_const.sub
          ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (m1.1.comp (late_meas _)))))
          measurable_const).inter (measurableSet_lt measurable_const
          (continuous_abs.measurable.comp (measurable_const.sub
            ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp m2.1))))
      simp only [B3]
      rw [(late_mp hc τ).measure_preimage ((late_meas _) hEm).nullMeasurableSet,
        (late_mp hc _).measure_preimage hEm.nullMeasurableSet]
      exact pc_step pl hc hch hwt i (hstep i hiI)
    have h4 : ρ (Ψ ⁻¹' SF) ≤ εF := by
      have hSF : MeasurableSet SF := by
        have hK : Measurable fun p : Film × Film => (pl.pc I 0 p.1).1 := hm.1.comp measurable_fst
        have m1 : Measurable fun p : Film × Film => |(pl.x : ℝ) - a I - (pl.pc I 0 p.1).1| :=
          continuous_abs.measurable.comp (measurable_const.sub
            ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp hK))
        have m2 : MeasurableSet {p : Film × Film |
            ¬ probe (initialWindow τ) (pl.x - (pl.pc I 0 p.1).1) 0 q₀ (tape p.2)} :=
          (meas_dep_set (K := fun p : Film × Film => (pl.pc I 0 p.1).1) hK
            (S := fun z => {p : Film × Film | probe (initialWindow τ) (pl.x - z) 0 q₀ (tape p.2)})
            fun z => measurable_snd (probe_film_meas _ _ _ _)).compl
        exact (measurableSet_le m1 measurable_const).inter m2
      refine slice_bound hΨ hSF fun G => ?_
      set z := (pl.pc I 0 G).1
      by_cases hz : |(pl.x : ℝ) - a I - z| ≤ θ I
      · have e : Prod.mk G ⁻¹' SF = {e | ¬ probe (initialWindow τ) (pl.x - z) 0 q₀ (tape e)} := by
          ext e
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, SF, z]
          exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩
        rw [e, ← (save_early ρ τ).measure_preimage (show MeasurableSet
          {e | ¬ probe (initialWindow τ) (pl.x - z) 0 q₀ (tape e)} from
            (probe_film_meas _ _ _ _).compl).nullMeasurableSet]
        exact hfin (pl.x - z) (by push_cast; convert hz using 2; ring)
      · have e : Prod.mk G ⁻¹' SF = ∅ := by
          ext e
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, SF, Set.mem_empty_iff_false, iff_false,
            not_and]
          intro h; exact absurd h hz
        rw [e, measure_empty]; exact bot_le
    calc ρ (B1 ∪ B2 ∪ (⋃ i ∈ range I, B3 i) ∪ Ψ ⁻¹' SF)
        ≤ ρ B1 + ρ B2 + ρ (⋃ i ∈ range I, B3 i) + ρ (Ψ ⁻¹' SF) := by
          refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
          refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
          exact measure_union_le _ _
      _ ≤ 0 + (∑ i ∈ range I, (pl.nn i : ℝ≥0∞) * c i) / Cs + ∑ i ∈ range I, ε i + εF := by
          gcongr
          · exact h1.le
          · exact (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum h3)
      _ = _ := by ring
  · -- pathwise
    intro f hf hbad
    simp only [Set.mem_union, not_or, Set.mem_iUnion, not_exists] at hbad
    obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4⟩ := hbad
    have hgood : pl.pcGood I τ f := by simpa [B1] using hb1
    have hS' : (pl.pc I τ f).2 ≤ Cs.toReal := by
      have : ENNReal.ofReal (pl.pc I τ f).2 < Cs := lt_of_not_ge hb2
      exact (ENNReal.ofReal_le_iff_le_toReal hCs').mp this.le
    -- the tests along the chain
    set g := late τ f
    have htest : ∀ j ≤ I, |(pl.x : ℝ) - a j - (pl.pc j (pl.tot I - pl.tot j) g).1| ≤ θ j := by
      intro j
      induction j with
      | zero => intro; simpa [Plan.pc] using hx
      | succ j ih =>
        intro hj
        have hjI : j < I := hj
        have hT := ih hjI.le
        have hn := hb3 j (Finset.mem_range.mpr hjI)
        simp only [B3, E, Set.mem_preimage, Set.mem_ofPred_eq, not_and, not_lt] at hn
        have ea : pl.tot I - pl.tot (j + 1) + pl.dur j = pl.tot I - pl.tot j := by
          have h1 := tot_mono pl hj
          rw [pl.tot_succ] at h1 ⊢
          apply NNReal.eq
          rw [NNReal.coe_add, NNReal.coe_sub h1, NNReal.coe_sub (le_trans le_add_self h1),
            NNReal.coe_add]
          ring
        have e1 : pl.pc j 0 (late (pl.dur j) (late (pl.tot I - pl.tot (j + 1)) g)) =
            pl.pc j (pl.tot I - pl.tot j) g := by
          rw [pc_late, pc_late, add_zero, ea]
        have e2 : pl.pc (j + 1) 0 (late (pl.tot I - pl.tot (j + 1)) g) =
            pl.pc (j + 1) (pl.tot I - pl.tot (j + 1)) g := by
          rw [pc_late, add_zero]
        rw [e1, e2] at hn
        exact hn hT
    have hTI := htest I le_rfl
    rw [tsub_self] at hTI
    set z := (pl.pc I 0 g).1 with hz
    have hz' : (pl.pc I τ f).1 = z := by rw [hz, pc_late pl I τ 0 f, add_zero]
    -- the final connection
    have hfinal : (q₀ : WithBot ℤ) ≤ passage (frames f) f.val.2 0 τ pl.x z := by
      have h4 : Ψ f ∉ SF := hb4
      simp only [SF, Set.mem_ofPred_eq, not_and, not_not, Ψ] at h4
      have hp := h4 hTI
      rw [roll_early] at hp
      have hp2 := (probe_roll_early hf τ (-z) pl.x z q₀).mp (by
        have e1 : pl.x + -z = pl.x - z := by ring
        have e2 : z + -z = 0 := by ring
        rw [e1, e2]; exact hp)
      exact_mod_cast (probe_early_iff hf τ pl.x z q₀).mp hp2
    obtain ⟨q, hq, hqv⟩ := pc_path hf pl I τ hgood
    rw [hz'] at hq
    refine ⟨q₀ + q, ?_, by push_cast; linarith⟩
    have hj := join_bound (b := f.val.2) (x := pl.x) (z := z) (y := 0) hf.1 (bot_le : (0 : Time) ≤ τ)
      (le_self_add : τ ≤ τ + pl.tot I)
    calc ((q₀ + q : ℤ) : WithBot ℤ) = q₀ + (q : WithBot ℤ) := WithBot.coe_add _ _
      _ ≤ _ := add_le_add hfinal hq
      _ ≤ _ := hj

end TetrominoDeposition.Sh.ChordEdge.Joining
