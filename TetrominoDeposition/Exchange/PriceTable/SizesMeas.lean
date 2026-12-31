/-
Le Chen. Fields 59 and 60 of Regular: the reached site and the number of
decisions are measurable. A chain is read at a countable dense set of times.
-/
module

public import TetrominoDeposition.Exchange.PriceTable.CappedField

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceTable

open Graphical Cell PriceSample

section Supremum

variable {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]

/-- A countable real supremum over random sets of indices, empty or unbounded
sets included. -/
lemma sSup_index_meas {E : ι → Set Ω} (hE : ∀ i, MeasurableSet (E i)) (c : ι → ℝ) :
    Measurable fun ω => sSup {x : ℝ | ∃ i, ω ∈ E i ∧ x = c i} := by
  let G (a : ℝ) : Set Ω := ⋂ i, {ω | ω ∈ E i → c i ≤ a}
  have hG (a : ℝ) : MeasurableSet (G a) := by
    refine MeasurableSet.iInter fun i => ?_
    by_cases h : c i ≤ a
    · simp [h]
    · have he : {ω | ω ∈ E i → c i ≤ a} = (E i)ᶜ := by ext; simp [h]
      rw [he]
      exact (hE i).compl
  let D : Set Ω := (⋃ m : ℕ, G m) ∩ ⋃ i, E i
  have hD : MeasurableSet D := (MeasurableSet.iUnion fun _ => hG _).inter (.iUnion hE)
  refine measurable_of_Iic fun a => ?_
  have he : (fun ω => sSup {x : ℝ | ∃ i, ω ∈ E i ∧ x = c i}) ⁻¹' Iic a =
      (D ∩ G a) ∪ (Dᶜ ∩ {_ω | (0:ℝ) ≤ a}) := by
    ext ω
    let V := {x : ℝ | ∃ i, ω ∈ E i ∧ x = c i}
    have hGa (q : ℝ) : ω ∈ G q ↔ ∀ x ∈ V, x ≤ q := by
      simp only [G, mem_iInter]
      exact ⟨fun h x ⟨i, hi, e⟩ => e ▸ h i hi, fun h i hi => h _ ⟨i, hi, rfl⟩⟩
    have hd : ω ∈ D ↔ BddAbove V ∧ V.Nonempty := by
      simp only [D, mem_inter_iff, mem_iUnion, hGa]
      refine and_congr ⟨fun ⟨m, hm⟩ => ⟨m, hm⟩, fun ⟨q, hq⟩ => ?_⟩
        ⟨fun ⟨i, hi⟩ => ⟨_, i, hi, rfl⟩, fun ⟨_, i, hi, _⟩ => ⟨i, hi⟩⟩
      obtain ⟨m, hm⟩ := exists_nat_ge q
      exact ⟨m, fun x hx => (hq hx).trans hm⟩
    change sSup V ≤ a ↔ (ω ∈ D ∧ ω ∈ G a) ∨ (ω ∉ D ∧ (0:ℝ) ≤ a)
    by_cases h : ω ∈ D
    · simp only [h, true_and, not_true_eq_false, false_and, or_false, hGa]
      exact csSup_le_iff (hd.mp h).1 (hd.mp h).2
    · have h0 : sSup V = 0 := by
        by_cases hb : BddAbove V
        · have hv : V = ∅ := not_nonempty_iff_eq_empty.mp fun hv => h (hd.mpr ⟨hb, hv⟩)
          rw [hv, Real.sSup_empty]
        · exact Real.sSup_of_not_bddAbove hb
      simp [h, h0]
  rw [he]
  exact (hD.inter (hG a)).union (hD.compl.inter (.const _))

end Supremum

section Chain

/-- The next ring of a chain, with a dense time just below it. -/
lemma chain_dense {n : Counts} (hn : regular n) {s t : Time} {k : ℕ} {x : ℤ} :
    chain n s (k+1) x (Ioc s t) ↔ ∃ j ∈ Finset.Icc (0:ℤ) 3, ∃ c ∈ Finset.Icc (-1:ℤ) 4, ∃ i : ℕ,
      s < CountingPath.d i ∧ CountingPath.d i ≤ t ∧ n (x-j) (CountingPath.d i) < n (x-j) t ∧
        chain n s k (x-j+c) (Ioc s (CountingPath.d i)) := by
  constructor
  · rintro ⟨u, hu, j, hj, hr, c, hc, ht⟩
    obtain ⟨i, h1, h2, h3⟩ : ∃ i, s < CountingPath.d i ∧ CountingPath.d i < u ∧
        chain n s k (x-j+c) (Ioc s (CountingPath.d i)) := by
      cases k with
      | zero =>
        obtain ⟨i, h1, h2⟩ := CountingPath.sample_between hu.1
        exact ⟨i, h1, h2, trivial⟩
      | succ k =>
        obtain ⟨v, hv, h⟩ := ht
        obtain ⟨i, h1, h2⟩ := CountingPath.sample_between hv.2
        exact ⟨i, hv.1.trans h1, h2, v, ⟨hv.1, h1.le⟩, h⟩
    have hm := (hn (x-j)).2.1
    exact ⟨j, hj, c, hc, i, h1, (h2.trans_le hu.2).le,
      ((hm.le_leftLim h2).trans_lt hr.2).trans_le (hm hu.2), h3⟩
  · rintro ⟨j, hj, c, hc, i, h1, _, h3, h4⟩
    have hl := before_arrival hn h3 le_rfl
    exact ⟨_, ⟨h1.trans hl, arrival_horizon _ _ _ _⟩, j, hj, (arrival_spec hn h3).1, c, hc,
      Graphical.chain_mono h4 fun _ hv => ⟨hv.1, hv.2.trans_lt hl⟩⟩

variable {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {S : Set Ω}

lemma chain_event_meas (hN : Measurable N) (hS : MeasurableSet S)
    (hg : ∀ ω ∈ S, regular (N ω)) (s : Time) (k : ℕ) : ∀ (x : ℤ) (t : Time),
    MeasurableSet {ω | ω ∈ S ∧ chain (N ω) s k x (Ioc s t)} := by
  induction k with
  | zero => intro x t; simpa [chain] using hS
  | succ k ih =>
    intro x t
    have hv (a : ℤ) (q : Time) : Measurable fun ω => N ω a q :=
      (measurable_pi_apply q).comp ((measurable_pi_apply a).comp hN)
    have he : {ω | ω ∈ S ∧ chain (N ω) s (k+1) x (Ioc s t)} =
        ⋃ j ∈ Finset.Icc (0:ℤ) 3, ⋃ c ∈ Finset.Icc (-1:ℤ) 4, ⋃ i : ℕ,
          {_ω | s < CountingPath.d i ∧ CountingPath.d i ≤ t} ∩
          ({ω | N ω (x-j) (CountingPath.d i) < N ω (x-j) t} ∩
            {ω | ω ∈ S ∧ chain (N ω) s k (x-j+c) (Ioc s (CountingPath.d i))}) := by
      ext ω
      simp only [mem_iUnion, exists_prop]
      constructor
      · rintro ⟨hω, h⟩
        obtain ⟨j, hj, c, hc, i, h1, h2, h3, h4⟩ := (chain_dense (hg ω hω)).mp h
        exact ⟨j, hj, c, hc, i, ⟨h1, h2⟩, h3, hω, h4⟩
      · rintro ⟨j, hj, c, hc, i, ⟨h1, h2⟩, h3, hω, h4⟩
        exact ⟨hω, (chain_dense (hg ω hω)).mpr ⟨j, hj, c, hc, i, h1, h2, h3, h4⟩⟩
    rw [he]
    exact .iUnion fun j => .iUnion fun _ => .iUnion fun c => .iUnion fun _ => .iUnion fun i =>
      (MeasurableSet.const _).inter ((measurableSet_lt (hv _ _) (hv _ _)).inter (ih _ _))

end Chain

section Fields

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : unitInterval} {N : Ω → Counts}
  {B : Ω → Bits} {W : ℕ → ℝ} {ζ g : ℝ} {good : Set Ω}

lemma passage_event_meas (hN : Measurable N) (hB : Measurable B) (hS : MeasurableSet good)
    (hg : ∀ ω ∈ good, Graphical.good (N ω)) (s t : Time) (x y : ℤ) :
    MeasurableSet {ω | ω ∈ good ∧ passage (N ω) (Cell.marks (B ω)) s t x y ≠ ⊥} := by
  obtain ⟨w⟩ := WbMeas.pvalW_all hN hB s t x y hS hg
  have he : {ω | ω ∈ good ∧ passage (N ω) (Cell.marks (B ω)) s t x y ≠ ⊥} = good ∩ w.botSᶜ := by
    ext ω
    refine and_congr_right fun hω => ?_
    rw [mem_compl_iff, ← w.bot_iff ω hω, WbMeas.pval_eq_wbmap]
    exact not_congr WithBot.map_eq_bot_iff.symm
  rw [he]
  exact hS.inter w.bot_meas.compl

lemma reach_meas_reg (hMC : MarkedClocks α P N B) (hG : GoodSet P N B ζ good) (n : ℕ)
    (l : Ordered.Offers) :
    Measurable ((priceFamily N B (α : ℝ) W ζ g good).sample n l).reach := by
  let T : ℝ := (n:ℝ) ^ (1+ζ)
  let E (i : ℚ × ℤ × ℤ) : Set Ω :=
    {_ω | 0 ≤ (i.1:ℝ) ∧ (i.1:ℝ) ≤ T ∧ (i.2.2 = l.j ∨ ∃ k : Fin l.size, l.site k = i.2.2)} ∩
    {ω | ω ∈ good ∧ passage (N ω) (Cell.marks (B ω)) (T - (i.1:ℝ)).toNNReal T.toNNReal
      i.2.1 i.2.2 ≠ ⊥}
  have hE (i) : MeasurableSet (E i) := (MeasurableSet.const _).inter
    (passage_event_meas hMC.1.1 hMC.2.1 hG.1 hG.2.2.1 _ _ _ _)
  have he : ((priceFamily N B (α : ℝ) W ζ g good).sample n l).reach = fun ω =>
      if ω ∈ good then sSup {x : ℝ | ∃ i, ω ∈ E i ∧ x = |(i.2.1:ℝ)|} else 0 := by
    funext ω
    change (if ω ∈ good then reachVal (N ω) (B ω) T.toNNReal T l else 0) = _
    split_ifs with hω
    · unfold reachVal
      refine congrArg sSup (Set.ext fun x => ?_)
      constructor
      · rintro ⟨q, y, st, h1, h2, h3, h4, h5⟩
        exact ⟨(q, y, st), ⟨⟨h1, h2, h3⟩, hω, h4⟩, h5⟩
      · rintro ⟨⟨q, y, st⟩, ⟨⟨h1, h2, h3⟩, _, h4⟩, h5⟩
        exact ⟨q, y, st, h1, h2, h3, h4, h5⟩
    · rfl
  rw [he]
  exact Measurable.ite hG.1 (sSup_index_meas hE _) measurable_const

lemma steps_meas_reg (hMC : MarkedClocks α P N B) (hG : GoodSet P N B ζ good) (n : ℕ)
    (l : Ordered.Offers) :
    Measurable ((priceFamily N B (α : ℝ) W ζ g good).sample n l).steps := by
  let T : ℝ := (n:ℝ) ^ (1+ζ)
  let R := ((priceFamily N B (α : ℝ) W ζ g good).sample n l).reach
  have hR : Measurable R := reach_meas_reg hMC hG n l
  let E (i : ℚ × ℚ × ℤ × ℕ) : Set Ω :=
    {_ω | 0 ≤ (i.1:ℝ) ∧ (i.1:ℝ) ≤ (i.2.1:ℝ) ∧ (i.2.1:ℝ) ≤ T} ∩
    ({ω | |(i.2.2.1:ℝ)| ≤ R ω + 5} ∩
    {ω | ω ∈ good ∧ chain (N ω) (i.1:ℝ).toNNReal (i.2.2.2+1) i.2.2.1
      (Ioc (i.1:ℝ).toNNReal (i.2.1:ℝ).toNNReal)})
  have hE (i) : MeasurableSet (E i) := (MeasurableSet.const _).inter
    ((measurableSet_le measurable_const (hR.add_const 5)).inter
      (chain_event_meas hMC.1.1 hG.1 (fun ω hω => (hG.2.2.1 ω hω).1) _ _ _ _))
  have he : ((priceFamily N B (α : ℝ) W ζ g good).sample n l).steps = fun ω =>
      if ω ∈ good then sSup {x : ℝ | ∃ i, ω ∈ E i ∧ x = ((i.2.2.2+1 : ℕ) : ℝ)} else 0 := by
    funext ω
    change (if ω ∈ good then stepsVal (N ω) (B ω) T.toNNReal T l else 0) = _
    split_ifs with hω
    · have hRω : R ω = reachVal (N ω) (B ω) T.toNNReal T l := ite_eq_left hω
      unfold stepsVal
      refine congrArg sSup (Set.ext fun x => ?_)
      constructor
      · rintro ⟨a, b, y, k, h1, h2, h3, h4, h5, h6⟩
        exact ⟨(a, b, y, k), ⟨⟨h1, h2, h3⟩, by simpa only [mem_ofPred_eq, hRω] using h4, hω, h5⟩, h6⟩
      · rintro ⟨⟨a, b, y, k⟩, ⟨⟨h1, h2, h3⟩, h4, _, h5⟩, h6⟩
        exact ⟨a, b, y, k, h1, h2, h3, by simpa only [mem_ofPred_eq, hRω] using h4, h5, h6⟩
    · rfl
  rw [he]
  exact Measurable.ite hG.1 (sSup_index_meas hE _) measurable_const

end Fields

end TetrominoDeposition.Exchange.PriceTable
