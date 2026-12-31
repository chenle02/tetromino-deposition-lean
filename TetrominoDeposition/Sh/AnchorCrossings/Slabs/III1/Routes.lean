/-
Le Chen. III.1, Chapter 20. Adapted from Ring/Join/Routes.lean for the square word length.
-/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III1.Reader

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.Crossing.Slab.III1
open Graphical Cell
open Ring.Join hiding Selector routeSet routeSet_meas step_route glue_walk selector_route_ae routes_ae walk_routes_ae

/-- J2 step 6, gluing (deterministic). If every step's data at every site lies in the
route event, the first K steps of the walk (cuts `cut top ls`, steps fitting under top)
glue to one route from the output x₀ at top to the walk's site at the bottom of step K,
of length ≥ Σ_{i<K} Ls i − (accumulated cost). -/
lemma glue_walk {Fs : ℕ → Bool → Catalogue × ℝ → ℤ × ℤ} {y : ℕ → ℝ} {x₀ : ℤ} {Ls : ℕ → ℝ}
    {top : Time} {ls : ℕ → Time} {n : Counts} {b : Bits} {θ : ℕ → ℝ}
    (hn : good n) (hsh : ∀ p, good (shift p n)) :
    ∀ K : ℕ, ∑ i ∈ Finset.range K, ls i ≤ top →
      (∀ k < K, ∀ p, (resumeAt (cut top ls k) (shiftCat p (n, marks b)), θ k) ∈ routeSet (Fs k) (ls k)) →
      ∃ cs q, Route n (marks b) (stepEnd top ls K) x₀ (Ioc (stepEnd top ls K) top) cs
          (walkG Fs y x₀ Ls (cut top ls) K ((n, marks b), θ)).1 q ∧
        (∑ i ∈ Finset.range K, Ls i) - (walkG Fs y x₀ Ls (cut top ls) K ((n, marks b), θ)).2 ≤ (cs.length : ℝ) := by
  intro K
  induction K with
  | zero =>
    intro _ _
    refine ⟨[], 0, ?_, by simp [walkG]⟩
    simp only [stepEnd, Finset.range_zero, Finset.sum_empty, tsub_zero, Ioc_self, walkG]
    exact Route.stop fun u hu => hu.elim
  | succ K ih =>
    intro hfit hR
    have hfit' : ∑ i ∈ Finset.range K, ls i ≤ top :=
      le_trans (Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (Nat.le_succ K))) hfit
    obtain ⟨cs, q, hr, hq⟩ := ih hfit' fun k hk p => hR k (hk.trans (Nat.lt_succ_self K)) p
    set p := (walkG Fs y x₀ Ls (cut top ls) K ((n, marks b), θ)).1
    set τ := decide ((p : ℝ) ≤ y K)
    set d := (resumeAt (cut top ls K) (shiftCat p (n, marks b)), θ K)
    have hd := hR K (Nat.lt_succ_self K) p τ
    obtain ⟨cs', q', hr', hq'⟩ := step_route hn (hsh p) (cut top ls K) (ls K) hd
    have hend := stepEnd_succ hfit
    rw [cut_eq_stepEnd, hend] at hr'
    have hle1 : stepEnd top ls (K + 1) ≤ stepEnd top ls K := hend ▸ le_self_add
    have hle2 : stepEnd top ls K ≤ top := tsub_le_self
    refine ⟨cs ++ cs', q' + q, join_route hle1 hle2 hr hr', ?_⟩
    simp only [walkG, stepOut, Finset.sum_range_succ]
    change (∑ i ∈ Finset.range K, Ls i) + Ls K -
      ((walkG Fs y x₀ Ls (cut top ls) K ((n, marks b), θ)).2 + max 0 (Ls K - ((Fs K τ d).2 : ℝ))) ≤
        ((cs ++ cs').length : ℝ)
    have hm : Ls K - ((Fs K τ d).2 : ℝ) ≤ max 0 (Ls K - ((Fs K τ d).2 : ℝ)) := le_max_right _ _
    have hq'' : ((Fs K τ d).2 : ℝ) = cs'.length := by exact_mod_cast hq'
    rw [List.length_append]
    push_cast
    linarith

universe w

variable {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

/-- The route clause of a selector at l ≥ t₁, as the route event, for the data of any
step: the record restarted at a and seen from p, with an independent coin. Almost surely
for (record, U) by the clause and `wordTest_iff`; for the data by `data_law`. -/
lemma selector_route_ae (h : MarkedClocks α P N M) {v : ℝ} {B : ℝ → ℝ} {c C t₁ : ℝ}
    {F : Time → Bool → Catalogue × ℝ → ℤ × ℤ} (hS : Selector.{w} α v B c C t₁ F)
    {l : Time} (hl : t₁ ≤ (l : ℝ)) {U : Ω → ℝ} (hUm : Measurable U) (hUl : HasLaw U unif P)
    (hI : IndepFun (fun ω => (N ω, M ω)) U P) (p : ℤ) (a : Time) :
    ∀ᵐ ω ∂P, (resumeAt a (shiftCat p (record N M ω)), U ω) ∈ routeSet (F l) l := by
  obtain ⟨hFm, -, hsp⟩ := hS l hl
  have hG := routeSet_meas hFm l
  have base : ∀ᵐ ω ∂P, (record N M ω, U ω) ∈ routeSet (F l) l := by
    filter_upwards [(hsp Ω P N M U h hUl hI).1, search_event h.1] with ω hω hg τ
    obtain ⟨cs,⟨q,hr⟩,eq⟩ := hω τ
    refine (wordTest_iff hg.1.1).mpr ⟨cs,q,hr,?_⟩
    simp [reward] at eq
    exact_mod_cast eq
  have hlaw := data_law h hUm hI p a
  rw [ae_iff] at base ⊢
  have e := hlaw.measure_mem_eq hG.compl
  simp only [preimage_compl] at e
  exact (show P {ω | ¬ (shiftCat p (resumeAt a (record N M ω)), U ω) ∈ routeSet (F l) l} = 0 by
    rw [show {ω | ¬ (shiftCat p (resumeAt a (record N M ω)), U ω) ∈ routeSet (F l) l} =
      ((fun ω => (shiftCat p (resumeAt a (record N M ω)), U ω)) ⁻¹' routeSet (F l) l)ᶜ from rfl, e]
    exact base)

/-- Almost surely on Ω × coins: the clocks and all their shifts are good, and for every
step k with l_k ≥ t₁ and every site p, the step's data is in the route event. -/
lemma routes_ae (h : MarkedClocks α P N M) {v : ℝ} {B : ℝ → ℝ} {c C t₁ : ℝ}
    {F : Time → Bool → Catalogue × ℝ → ℤ × ℤ} (hS : Selector.{w} α v B c C t₁ F)
    (ls g : ℕ → Time) :
    ∀ᵐ q ∂(P.prod coins), (good (N q.1) ∧ ∀ p, good (shift p (N q.1))) ∧
      ∀ k, t₁ ≤ (ls k : ℝ) → ∀ p,
        (resumeAt (g k) (shiftCat p (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q)),
          q.2 k) ∈ routeSet (F (ls k)) (ls k) := by
  obtain ⟨hM, hUm, -, hUl, hXU⟩ := coin_space (P := P) h
  have hgood : ∀ᵐ q ∂(P.prod coins), good (N q.1) ∧ ∀ p, good (shift p (N q.1)) := by
    filter_upwards [search_event hM.1,
      ae_all_iff.mpr fun p => (depth_and_good (shifted_inputs hM p).1).2] with q h1 h2
    exact ⟨h1.1, h2⟩
  have hsteps : ∀ᵐ q ∂(P.prod coins), ∀ k, t₁ ≤ (ls k : ℝ) → ∀ p,
      (resumeAt (g k) (shiftCat p (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q)),
        q.2 k) ∈ routeSet (F (ls k)) (ls k) := by
    refine ae_all_iff.mpr fun k => ?_
    by_cases hk : t₁ ≤ (ls k : ℝ)
    · filter_upwards [ae_all_iff.mpr fun p => selector_route_ae hM hS hk (hUm k) (hUl k)
        (hXU.comp measurable_id (measurable_pi_apply k)) p (g k)] with q hq _ p
      exact hq p
    · exact Filter.Eventually.of_forall fun q h' => (hk h').elim
  filter_upwards [hgood, hsteps] with q h1 h2
  exact ⟨h1, h2⟩

/-- J2 step 6 for the walk. If the first K steps fit under top and use the selector at
lengths ≥ t₁, then almost surely on Ω × coins they glue to one route of the clocks from
the output x₀ at top to the walk's site at the bottom of step K, of length ≥
Σ_{i<K} Ls i − (accumulated cost). -/
lemma walk_routes_ae (h : MarkedClocks α P N M) {v : ℝ} {B : ℝ → ℝ} {c C t₁ : ℝ}
    {F : Time → Bool → Catalogue × ℝ → ℤ × ℤ} (hS : Selector.{w} α v B c C t₁ F)
    {Fs : ℕ → Bool → Catalogue × ℝ → ℤ × ℤ} {y : ℕ → ℝ} {x₀ : ℤ} {Ls : ℕ → ℝ}
    {top : Time} {ls : ℕ → Time} (K : ℕ) (hfit : ∑ i ∈ Finset.range K, ls i ≤ top)
    (hFs : ∀ k < K, Fs k = F (ls k)) (hls : ∀ k < K, t₁ ≤ (ls k : ℝ)) :
    ∀ᵐ q ∂(P.prod coins), ∃ cs r, Route (N q.1) (marks (M q.1)) (stepEnd top ls K) x₀
        (Ioc (stepEnd top ls K) top) cs (walkG Fs y x₀ Ls (cut top ls) K
          (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i)).1 r ∧
      (∑ i ∈ Finset.range K, Ls i) - (walkG Fs y x₀ Ls (cut top ls) K
          (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i)).2 ≤ (cs.length : ℝ) := by
  filter_upwards [routes_ae h hS ls (cut top ls)] with q hq
  exact glue_walk (b := M q.1) hq.1.1 hq.1.2 K hfit fun k hk p => by rw [hFs k hk]; exact hq.2 k (hls k hk) p

end TetrominoDeposition.Sh.Crossing.Slab.III1
