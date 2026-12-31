/-
Le Chen. T:sh-order, I10c. P:sh-bar-count III.1, Chapter 20. Measurable steering and
gluing. Adapted from this repository, Ring.Join.Routes (routeSet through walk_routes_ae).
-/
module

public import TetrominoDeposition.Sh.UprightConnectionsProofChoice

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.Upright.Joins

open Graphical Cell Ring.Join

universe w

/-- A countable test for both prescribed choices. Equality of the mark
array to the full array is retained through translation of the record. -/
def stepEvent (F : Bool → Catalogue × ℝ → ℤ × ℤ) (l : Time) : Set (Catalogue × ℝ) :=
  {d | d.1.2 = marks full ∧ ∀ τ, reaches 0 l 0 (F τ d).1 (F τ d).2 d.1.1}

lemma stepEvent_meas {F : Bool → Catalogue × ℝ → ℤ × ℤ}
    (hF : ∀ τ, Measurable (F τ)) (l : Time) : MeasurableSet (stepEvent F l) := by
  unfold stepEvent
  rw [ofPred_and]
  refine MeasurableSet.inter (measurableSet_eq_fun measurable_fst.snd measurable_const)
    (test_forall fun τ => ?_)
  have e : {d | reaches 0 l 0 (F τ d).1 (F τ d).2 d.1.1} =
      ⋃ o : ℤ × ℤ, (F τ ⁻¹' {o}) ∩ {d | reaches 0 l 0 o.1 o.2 d.1.1} := by
    ext d
    simp
  rw [e]
  exact MeasurableSet.iUnion fun o =>
    ((hF τ) (measurableSet_singleton o)).inter (measurable_fst.fst (reaches_meas _ _ _ _ _))

lemma realize_step {n : Counts} {b : Marks} (hn : good n) {p : ℤ} (hp : good (shift p n))
    (a l : Time) {Z Q : ℤ} (hb : (resumeAt a (shiftCat p (n,b))).2 = marks full)
    (h : reaches 0 l 0 Z Q (resumeAt a (shiftCat p (n,b))).1) :
    ∃ cs q, WeightedRoute n b a p (Ioc a (a + l)) cs (p + Z) q ∧ Q ≤ q := by
  have hg : good (resumeAt a (shiftCat p (n,b))).1 := elapsed_good hp a
  obtain ⟨cs,q,⟨⟨r,hr⟩,hw⟩,hq⟩ := (reaches_iff hg.1 zero_le).mp h
  rw [← hb] at hr
  have h1 := route_shift (n := (resumeAt a (n,b)).1) (b := (resumeAt a (n,b)).2) p hr
  have h2 := ((resume_routes hn a b).2 (win l) (0 + p) cs (Z + p) r).mp h1
  simp only [win, add_zero, zero_add] at h2
  exact ⟨cs,q,⟨⟨r,by rwa [add_comm Z p] at h2⟩,hw⟩,hq⟩

/-- J2 step 6, gluing (deterministic). If every step's data at every site lies in the
route event, the first K steps of the walk (cuts `cut top ls`, steps fitting under top)
glue to one route from the output x₀ at top to the walk's site at the bottom of step K,
of weight ≥ Σ_{i<K} Ls i − (accumulated cost). -/
lemma glue_steps {Fs : ℕ → Bool → Catalogue × ℝ → ℤ × ℤ} {y : ℕ → ℝ} {x₀ : ℤ} {Ls : ℕ → ℝ}
    {top : Time} {ls : ℕ → Time} {n : Counts} {b : Marks} {θ : ℕ → ℝ}
    (hn : good n) (hsh : ∀ p, good (shift p n)) :
    ∀ K : ℕ, ∑ i ∈ Finset.range K, ls i ≤ top →
      (∀ k < K, ∀ p, (resumeAt (cut top ls k) (shiftCat p (n, b)), θ k) ∈ stepEvent (Fs k) (ls k)) →
      ∃ cs q, WeightedRoute n b (stepEnd top ls K) x₀ (Ioc (stepEnd top ls K) top) cs
          (walkG Fs y x₀ Ls (cut top ls) K ((n, b), θ)).1 q ∧
        (∑ i ∈ Finset.range K, Ls i) - (walkG Fs y x₀ Ls (cut top ls) K ((n, b), θ)).2 ≤ q := by
  intro K
  induction K with
  | zero =>
    intro _ _
    refine ⟨[], 0, ?_, by simp [walkG]⟩
    simp only [stepEnd, Finset.range_zero, Finset.sum_empty, tsub_zero, Ioc_self, walkG]
    exact empty_route _ _
  | succ K ih =>
    intro hfit hR
    have hfit' : ∑ i ∈ Finset.range K, ls i ≤ top :=
      le_trans (Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (Nat.le_succ K))) hfit
    obtain ⟨cs, q, hr, hq⟩ := ih hfit' fun k hk p => hR k (hk.trans (Nat.lt_succ_self K)) p
    set p := (walkG Fs y x₀ Ls (cut top ls) K ((n, b), θ)).1
    set τ := decide ((p : ℝ) ≤ y K)
    set d := (resumeAt (cut top ls K) (shiftCat p (n, b)), θ K)
    have hd := hR K (Nat.lt_succ_self K) p
    obtain ⟨cs', q', hr', hq'⟩ := realize_step hn (hsh p) (cut top ls K) (ls K) hd.1 (hd.2 τ)
    have hend := stepEnd_succ hfit
    rw [cut_eq_stepEnd, hend] at hr'
    have hle1 : stepEnd top ls (K + 1) ≤ stepEnd top ls K := hend ▸ le_self_add
    have hle2 : stepEnd top ls K ≤ top := tsub_le_self
    refine ⟨cs ++ cs', q' + q, join_weighted hle1 hle2 hr hr', ?_⟩
    simp only [walkG, stepOut, Finset.sum_range_succ]
    change (∑ i ∈ Finset.range K, Ls i) + Ls K -
      ((walkG Fs y x₀ Ls (cut top ls) K ((n, b), θ)).2 + max 0 (Ls K - ((Fs K τ d).2 : ℝ))) ≤
        ((q' + q : ℤ) : ℝ)
    have hm : Ls K - ((Fs K τ d).2 : ℝ) ≤ max 0 (Ls K - ((Fs K τ d).2 : ℝ)) := le_max_right _ _
    have hq'' : ((Fs K τ d).2 : ℝ) ≤ q' := by exact_mod_cast hq'
    push_cast
    linarith

variable {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

/-- The route clause of a selector at l ≥ t₁, as the route event, for the data of any
step: the record restarted at a and seen from p, with an independent coin. Almost surely
for (record, U) by the clause and `reaches_iff`; for the data by `data_law`. -/
lemma stepEvent_ae (h : MarkedClocks α P N M) {v : ℝ} {B : ℝ → ℝ} {c C t₁ : ℝ}
    {F : Time → Bool → Catalogue × ℝ → ℤ × ℤ} (hS : WeightedSelector.{w} α v B c C t₁ F)
    {l : Time} (hl : t₁ ≤ (l : ℝ)) {U : Ω → ℝ} (hUm : Measurable U) (hUl : HasLaw U unif P)
    (hI : IndepFun (fun ω => (N ω, M ω)) U P) (p : ℤ) (a : Time) :
    ∀ᵐ ω ∂P, (resumeAt a (shiftCat p (record N M ω)), U ω) ∈ stepEvent (F l) l := by
  obtain ⟨hFm, -, hsp⟩ := hS l hl
  have hG := stepEvent_meas hFm l
  have base : ∀ᵐ ω ∂P, (record N M ω, U ω) ∈ stepEvent (F l) l := by
    filter_upwards [(hsp Ω P N M U h hUl hI).1, search_event h.1] with ω hω hg
    refine ⟨hω.1,fun τ => ?_⟩
    obtain ⟨cs,hr⟩ := hω.2 τ
    exact (reaches_iff hg.1.1 zero_le).mpr ⟨cs,_,hr,le_rfl⟩
  have hlaw := data_law h hUm hI p a
  rw [ae_iff] at base ⊢
  have e := hlaw.measure_mem_eq hG.compl
  simp only [preimage_compl] at e
  exact (show P {ω | ¬ (shiftCat p (resumeAt a (record N M ω)), U ω) ∈ stepEvent (F l) l} = 0 by
    rw [show {ω | ¬ (shiftCat p (resumeAt a (record N M ω)), U ω) ∈ stepEvent (F l) l} =
      ((fun ω => (shiftCat p (resumeAt a (record N M ω)), U ω)) ⁻¹' stepEvent (F l) l)ᶜ from rfl, e]
    exact base)

/-- Almost surely on Ω × coins: the clocks and all their shifts are good, and for every
step k with l_k ≥ t₁ and every site p, the step's data is in the route event. -/
lemma all_steps_ae (h : MarkedClocks α P N M) {v : ℝ} {B : ℝ → ℝ} {c C t₁ : ℝ}
    {F : Time → Bool → Catalogue × ℝ → ℤ × ℤ} (hS : WeightedSelector.{w} α v B c C t₁ F)
    (ls g : ℕ → Time) :
    ∀ᵐ q ∂(P.prod coins), (good (N q.1) ∧ ∀ p, good (shift p (N q.1))) ∧
      ∀ k, t₁ ≤ (ls k : ℝ) → ∀ p,
        (resumeAt (g k) (shiftCat p (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q)),
          q.2 k) ∈ stepEvent (F (ls k)) (ls k) := by
  obtain ⟨hM, hUm, -, hUl, hXU⟩ := coin_space (P := P) h
  have hgood : ∀ᵐ q ∂(P.prod coins), good (N q.1) ∧ ∀ p, good (shift p (N q.1)) := by
    filter_upwards [search_event hM.1,
      ae_all_iff.mpr fun p => (depth_and_good (shifted_inputs hM p).1).2] with q h1 h2
    exact ⟨h1.1, h2⟩
  have hsteps : ∀ᵐ q ∂(P.prod coins), ∀ k, t₁ ≤ (ls k : ℝ) → ∀ p,
      (resumeAt (g k) (shiftCat p (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q)),
        q.2 k) ∈ stepEvent (F (ls k)) (ls k) := by
    refine ae_all_iff.mpr fun k => ?_
    by_cases hk : t₁ ≤ (ls k : ℝ)
    · filter_upwards [ae_all_iff.mpr fun p => stepEvent_ae hM hS hk (hUm k) (hUl k)
        (hXU.comp measurable_id (measurable_pi_apply k)) p (g k)] with q hq _ p
      exact hq p
    · exact Filter.Eventually.of_forall fun q h' => (hk h').elim
  filter_upwards [hgood, hsteps] with q h1 h2
  exact ⟨h1, h2⟩

/-- J2 step 6 for the walk. If the first K steps fit under top and use the selector at
lengths ≥ t₁, then almost surely on Ω × coins they glue to one route of the clocks from
the output x₀ at top to the walk's site at the bottom of step K, of weight ≥
Σ_{i<K} Ls i − (accumulated cost). -/
lemma realize_walk (h : MarkedClocks α P N M) {v : ℝ} {B : ℝ → ℝ} {c C t₁ : ℝ}
    {F : Time → Bool → Catalogue × ℝ → ℤ × ℤ} (hS : WeightedSelector.{w} α v B c C t₁ F)
    {Fs : ℕ → Bool → Catalogue × ℝ → ℤ × ℤ} {y : ℕ → ℝ} {x₀ : ℤ} {Ls : ℕ → ℝ}
    {top : Time} {ls : ℕ → Time} (K : ℕ) (hfit : ∑ i ∈ Finset.range K, ls i ≤ top)
    (hFs : ∀ k < K, Fs k = F (ls k)) (hls : ∀ k < K, t₁ ≤ (ls k : ℝ)) :
    ∀ᵐ q ∂(P.prod coins), ∃ cs r, WeightedRoute (N q.1) (marks (M q.1)) (stepEnd top ls K) x₀
        (Ioc (stepEnd top ls K) top) cs (walkG Fs y x₀ Ls (cut top ls) K
          (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i)).1 r ∧
      (∑ i ∈ Finset.range K, Ls i) - (walkG Fs y x₀ Ls (cut top ls) K
          (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i)).2 ≤ r := by
  filter_upwards [all_steps_ae h hS ls (cut top ls)] with q hq
  exact glue_steps hq.1.1 hq.1.2 K hfit fun k hk p => by rw [hFs k hk]; exact hq.2 k (hls k hk) p

end TetrominoDeposition.Sh.Upright.Joins
