/-
Le Chen. Exact P.real product formula for events on pairwise disjoint ordered time intervals,
via sequential restart independence and record proxies. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleRatioProxy

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace PhysicalScaleRatio

/-- Resume composition on records with monotone counts. -/
lemma resumeAt_comp_of_mono {n : Counts} (hn : ∀ i, Monotone (n i)) (b : Marks)
    (a s : Time) :
    resumeAt (a + s) (n, b) = resumeAt s (resumeAt a (n, b)) := by
  apply Prod.ext
  · funext i t
    simp only [resumeAt, add_assoc]
    have h1 : n i a ≤ n i (a + (s + t)) := hn i (by simp)
    have h2 : n i a ≤ n i (a + s) := hn i (by simp)
    have h3 : n i (a + s) ≤ n i (a + (s + t)) := hn i (by simp)
    omega
  · funext p
    simp only [resumeAt]
    have hidx : n p.1 (a + s) + p.2 =
        n p.1 a + ((n p.1 (a + s) - n p.1 a) + p.2) := by
      have h1 : n p.1 a ≤ n p.1 (a + s) := hn p.1 (by simp)
      omega
    exact congrArg (fun k => b (p.1, k)) hidx

section Product

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : unitInterval}
  {N : Ω → Counts} {M : Ω → Bits}

omit [MeasurableSpace Ω] in
lemma preStopped_factor {t u : Time} (htu : t ≤ u) {ω : Ω}
    (hωm : ∀ i, Monotone (N ω i)) :
    preStopped N M t ω = stopExtract t (preStopped N M u ω) :=
  (stopped_eq_stopExtract hωm (marks (M ω)) htu).symm

lemma RecProx.stopped_le [IsProbabilityMeasure P] (hM : MarkedClocks α P N M)
    {hi u : Time} (hiu : hi ≤ u) {E : Set Ω}
    (h : RecProx P (preStopped N M hi) E) :
    RecProx P (preStopped N M u) E := by
  obtain ⟨S, hS, he⟩ := h
  refine ⟨stopExtract hi ⁻¹' S, hS.preimage (measurable_stopExtract hi), ?_⟩
  have hm := measurable_N_mono hM
  have hfin : ∀ᵐ ω ∂P, preStopped N M hi ω = stopExtract hi (preStopped N M u ω) := by
    filter_upwards [hm] with ω hωm
    exact preStopped_factor hiu hωm
  filter_upwards [he, hfin] with ω e hf
  simp only [Set.mem_preimage] at e ⊢
  rw [← hf]
  exact e

lemma RecProx.resume_shift [IsProbabilityMeasure P] (hM : MarkedClocks α P N M)
    {a s : Time} {E : Set Ω}
    (h : RecProx P (preResume N M (a + s)) E) :
    RecProx P (preResume N M a) E := by
  obtain ⟨S, hS, he⟩ := h
  refine ⟨resumeAt s ⁻¹' S, hS.preimage (measurable_resumeAt s), ?_⟩
  have hm := measurable_N_mono hM
  have hcomp : ∀ᵐ ω ∂P, preResume N M (a + s) ω = resumeAt s (preResume N M a ω) := by
    filter_upwards [hm] with ω hωm
    exact resumeAt_comp_of_mono hωm (marks (M ω)) a s
  filter_upwards [he, hcomp] with ω e hc
  simp only [Set.mem_preimage] at e ⊢
  rw [← hc]
  exact e

lemma RecProx.of_finset (f : Ω → Counts × Marks) (s : Finset ℕ) (E : ℕ → Set Ω)
    (h : ∀ i ∈ s, RecProx P f (E i)) :
    RecProx P f (⋂ i ∈ s, E i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Set.univ, MeasurableSet.univ, ?_⟩
    filter_upwards with ω
    simp
  | @insert i s hi ih =>
    rw [Finset.set_biInter_insert]
    exact (h i (Finset.mem_insert_self i s)).inter
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- Exact product of probabilities for measurable-proxy events on disjoint
intervals in increasing time order. -/
lemma measureReal_prod_of_interval_prox [IsProbabilityMeasure P]
    (hM : MarkedClocks α P N M) (E : ℕ → Set Ω) (lo hi : ℕ → Time)
    (hord : ∀ i j : ℕ, i < j → hi i ≤ lo j)
    (hstop : ∀ i : ℕ, RecProx P (preStopped N M (hi i)) (E i))
    (hres : ∀ (i : ℕ) (c s : Time), c + s = lo i →
      RecProx P (preResume N M c) (E i)) (n : ℕ) :
    P.real (⋂ i ∈ Finset.range n, E i) = ∏ i ∈ Finset.range n, P.real (E i) := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    have hE1 : RecProx P (preStopped N M (lo n)) (⋂ i ∈ Finset.range n, E i) := by
      apply RecProx.of_finset
      intro i hi'
      have hin : i < n := Finset.mem_range.mp hi'
      exact (hstop i).stopped_le hM (hord i n hin)
    have hE2 : RecProx P (preResume N M (lo n)) (E n) :=
      hres n (lo n) 0 (by simp)
    have hcut := measureReal_inter_of_cut_prox hM (lo n) hE1 hE2
    rw [Finset.range_add_one, Finset.set_biInter_insert, Set.inter_comm]
    rw [hcut, ih, Finset.prod_insert Finset.notMem_range_self]
    exact mul_comm _ _

end Product

end PhysicalScaleRatio

end TetrominoDeposition.Cell
