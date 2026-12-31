/-
Le Chen. Joins, stage J2 step 6: routes. Book, Chapter 16 with L:tt-directions (the realized
reward Q is a weight of a route, almost surely).

Each walk step's choice carries a route of weight ≥ Q: the route clause of the Selector
(Directions' first clause) as the measurable probe event `routeSet`, moved to
the data of the step (record restarted at the step's bottom and seen from the walk's site) by
`data_law`, then to the original clocks by `route_shift` and `resume_routes`; the steps are
glued by `join_route`.
-/
module

public import TetrominoDeposition.Ring.Join.LastStage
public import TetrominoDeposition.Cell.Probe
public import TetrominoDeposition.Cell.JoinRoute

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Ring.Join

open Graphical Cell

/-- The window (0, l]. -/
def win (l : Time) : Window := ⟨(0, l), zero_le⟩

/-- The route event of a choice F at duration l: for both signs, some route of the
data from the output 0 at l to the input Z at 0 has weight ≥ Q (`probe`). -/
def routeSet (F : Bool → Catalogue × ℝ → ℤ × ℤ) (l : Time) : Set (Catalogue × ℝ) :=
  {d | ∀ τ, probe (win l) (F τ d).1 0 (F τ d).2 d.1}

lemma routeSet_meas {F : Bool → Catalogue × ℝ → ℤ × ℤ} (hF : ∀ τ, Measurable (F τ)) (l : Time) :
    MeasurableSet (routeSet F l) := by
  have e : routeSet F l = ⋂ τ, ⋃ o : ℤ × ℤ,
      (F τ ⁻¹' {o}) ∩ (Prod.fst ⁻¹' {r | probe (win l) o.1 0 o.2 r}) := by
    ext d
    simp only [routeSet, mem_ofPred_eq, mem_iInter, mem_iUnion, mem_inter_iff, mem_preimage,
      mem_singleton_iff]
    exact forall_congr' fun τ => ⟨fun h => ⟨_, rfl, h⟩, fun ⟨o, ho, h⟩ => ho ▸ h⟩
  rw [e]
  exact MeasurableSet.iInter fun τ => MeasurableSet.iUnion fun o =>
    ((hF τ) (measurableSet_singleton o)).inter (measurable_fst (probe_meas _ _ _ _))

/-- One step, deterministic. The probe of the step's data (the record restarted at a
and seen from p) gives a route of the original record over (a, a+l] from the output p
at a + l to the input p + Z at a, of weight ≥ Q. -/
lemma step_route {n : Counts} {b : Marks} (hn : good n) {p : ℤ} (hp : good (shift p n))
    (a l : Time) {Z Q : ℤ} (h : probe (win l) Z 0 Q (resumeAt a (shiftCat p (n, b)))) :
    ∃ cs q, Route n b a p (Ioc a (a + l)) cs (p + Z) q ∧ Q ≤ q := by
  have hg : good (resumeAt a (shiftCat p (n, b))).1 := elapsed_good hp a
  obtain ⟨q, ⟨cs, hr⟩, hq⟩ := (probe_iff (b := (resumeAt a (shiftCat p (n, b))).2) hg).mp h
  have h1 := route_shift (n := (resumeAt a (n, b)).1) (b := (resumeAt a (n, b)).2) p hr
  have h2 := ((resume_routes hn a b).2 (win l) (0 + p) cs (Z + p) q).mp h1
  simp only [win, add_zero, zero_add] at h2
  exact ⟨cs, q, by rwa [add_comm Z p] at h2, hq⟩

/-- The bottom of the k-th step: top minus the first k lengths. -/
def stepEnd (top : Time) (ls : ℕ → Time) (k : ℕ) : Time := top - ∑ i ∈ Finset.range k, ls i

lemma stepEnd_succ {top : Time} {ls : ℕ → Time} {k : ℕ}
    (hk : ∑ i ∈ Finset.range (k + 1), ls i ≤ top) :
    stepEnd top ls (k + 1) + ls k = stepEnd top ls k := by
  unfold stepEnd
  rw [Finset.sum_range_succ] at hk ⊢
  rw [tsub_add_eq_tsub_tsub, tsub_add_cancel_of_le]
  exact le_tsub_of_add_le_left hk

lemma cut_eq_stepEnd (top : Time) (ls : ℕ → Time) (k : ℕ) :
    cut top ls k = stepEnd top ls (k + 1) := rfl

/-- J2 step 6, gluing (deterministic). If every step's data at every site lies in the
route event, the first K steps of the walk (cuts `cut top ls`, steps fitting under top)
glue to one route from the output x₀ at top to the walk's site at the bottom of step K,
of weight ≥ Σ_{i<K} Ls i − (accumulated cost). -/
lemma glue_walk {Fs : ℕ → Bool → Catalogue × ℝ → ℤ × ℤ} {y : ℕ → ℝ} {x₀ : ℤ} {Ls : ℕ → ℝ}
    {top : Time} {ls : ℕ → Time} {n : Counts} {b : Marks} {θ : ℕ → ℝ}
    (hn : good n) (hsh : ∀ p, good (shift p n)) :
    ∀ K : ℕ, ∑ i ∈ Finset.range K, ls i ≤ top →
      (∀ k < K, ∀ p, (resumeAt (cut top ls k) (shiftCat p (n, b)), θ k) ∈ routeSet (Fs k) (ls k)) →
      ∃ cs q, Route n b (stepEnd top ls K) x₀ (Ioc (stepEnd top ls K) top) cs
          (walkG Fs y x₀ Ls (cut top ls) K ((n, b), θ)).1 q ∧
        (∑ i ∈ Finset.range K, Ls i) - (walkG Fs y x₀ Ls (cut top ls) K ((n, b), θ)).2 ≤ q := by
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
    set p := (walkG Fs y x₀ Ls (cut top ls) K ((n, b), θ)).1
    set τ := decide ((p : ℝ) ≤ y K)
    set d := (resumeAt (cut top ls K) (shiftCat p (n, b)), θ K)
    have hd := hR K (Nat.lt_succ_self K) p τ
    obtain ⟨cs', q', hr', hq'⟩ := step_route hn (hsh p) (cut top ls K) (ls K) hd
    have hend := stepEnd_succ hfit
    rw [cut_eq_stepEnd, hend] at hr'
    have hle1 : stepEnd top ls (K + 1) ≤ stepEnd top ls K := hend ▸ le_self_add
    have hle2 : stepEnd top ls K ≤ top := tsub_le_self
    refine ⟨cs ++ cs', q' + q, join_route hle1 hle2 hr hr', ?_⟩
    simp only [walkG, stepOut, Finset.sum_range_succ]
    change (∑ i ∈ Finset.range K, Ls i) + Ls K -
      ((walkG Fs y x₀ Ls (cut top ls) K ((n, b), θ)).2 + max 0 (Ls K - ((Fs K τ d).2 : ℝ))) ≤
        ((q' + q : ℤ) : ℝ)
    have hm : Ls K - ((Fs K τ d).2 : ℝ) ≤ max 0 (Ls K - ((Fs K τ d).2 : ℝ)) := le_max_right _ _
    have hq'' : ((Fs K τ d).2 : ℝ) ≤ q' := by exact_mod_cast hq'
    push_cast
    linarith

section Probability

universe w

variable {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

/-- The route clause of a selector at l ≥ t₁, as the route event, for the data of any
step: the record restarted at a and seen from p, with an independent coin. Almost surely
for (record, U) by the clause and `probe_iff`; for the data by `data_law`. -/
lemma selector_route_ae (h : MarkedClocks α P N M) {v : ℝ} {B : ℝ → ℝ} {c C t₁ : ℝ}
    {F : Time → Bool → Catalogue × ℝ → ℤ × ℤ} (hS : Selector.{w} α v B c C t₁ F)
    {l : Time} (hl : t₁ ≤ (l : ℝ)) {U : Ω → ℝ} (hUm : Measurable U) (hUl : HasLaw U unif P)
    (hI : IndepFun (fun ω => (N ω, M ω)) U P) (p : ℤ) (a : Time) :
    ∀ᵐ ω ∂P, (resumeAt a (shiftCat p (record N M ω)), U ω) ∈ routeSet (F l) l := by
  obtain ⟨hFm, -, hsp⟩ := hS l hl
  have hG := routeSet_meas hFm l
  have base : ∀ᵐ ω ∂P, (record N M ω, U ω) ∈ routeSet (F l) l := by
    filter_upwards [(hsp Ω P N M U h hUl hI).1, search_event h.1] with ω hω hg τ
    exact (probe_iff hg.1).mpr ⟨_, hω τ, le_rfl⟩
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
the output x₀ at top to the walk's site at the bottom of step K, of weight ≥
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
          (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i)).2 ≤ r := by
  filter_upwards [routes_ae h hS ls (cut top ls)] with q hq
  exact glue_walk hq.1.1 hq.1.2 K hfit fun k hk p => by rw [hFs k hk]; exact hq.2 k (hls k hk) p

lemma stageOf_lt {m : ℕ → ℕ} (hm : ∀ j, 1 ≤ m j) {k J : ℕ} (hk : k < cumul m J) :
    stageOf hm k < J := by
  cases J with
  | zero => simp [cumul] at hk
  | succ J => exact Nat.lt_succ_of_le (Nat.find_le hk)

/-- J2 steps 4–6 for one pair: one route over (s, top] from the output x at top to the
input y at s. Except with (P × coins)-probability ≤ (Cst + 16) e^{−u} there is a route of
the clocks with v t − weight ≤ K₂ B(t) u^{1/(2a)} + v h_J (h_J < 2 m_J ts): the walk's
steps carry routes of weight ≥ Q (`walk_routes_ae`, Selector route clause), glued with
the last stage's route of weight ≥ 0 (`one_pair_last`) by `join_route`. -/
lemma pair_route (hα : 0 < (α : ℝ)) (h : MarkedClocks α P N M)
    {v : ℝ} {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) {c C t₁ : ℝ}
    {F : Time → Bool → Catalogue × ℝ → ℤ × ℤ} (hc : 0 < c) (hC : 0 < C)
    (hS : Selector.{w} α v B c C t₁ F) {D : ℝ} (hD : 1 ≤ D) :
    ∃ C₁ K₂ Cst ts : ℝ, 1 ≤ C₁ ∧ 0 ≤ K₂ ∧ 0 ≤ Cst ∧ 0 < ts ∧
      ∀ (u t : ℝ) (top s : Time) (x y : ℤ), 1 ≤ u → u * ts ≤ t → t ≤ (top : ℝ) →
        (s : ℝ) + t = top → |(y : ℝ) - x| ≤ D * B t ^ 2 →
        ∃ J : ℕ, stageLen t J < 2 * stageCount C₁ (2 * a)⁻¹ u J * ts ∧
          (P.prod coins) {q | ¬ ∃ cs r, Route (N q.1) (marks (M q.1)) s x (Ioc s top) cs y r ∧
              v * t - r ≤ K₂ * B t * u ^ (2 * a)⁻¹ + v * stageLen t J} ≤
            ENNReal.ofReal ((Cst + 16) * exp (-u)) := by
  obtain ⟨C₁, K₂, Cst, ts, hC₁, hK₂, hCst, hts, hone⟩ := one_pair_last hα h hR hc hC hS hD
  refine ⟨C₁, K₂, Cst, ts, hC₁, hK₂, hCst, hts, ?_⟩
  intro u t top s x y hu ht htop hs hxy
  have hk0 : (0 : ℝ) ≤ (2 * a)⁻¹ := inv_nonneg.mpr (by linarith [hR.2.1])
  have hm : ∀ j, 1 ≤ stageCount C₁ (2 * a)⁻¹ u j := stageCount_pos hC₁ hk0 hu
  have htt : 0 ≤ t := le_trans (by positivity) ht
  obtain ⟨J, hJw, hJ3, -, hP⟩ := hone u t top s x y hm hu ht htop hs hxy
  refine ⟨J, hJ3, ?_⟩
  set l : ℕ → Time := fun j => Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j)
  set ls : ℕ → Time := fun k => l (stageOf hm k)
  set K := cumul (stageCount C₁ (2 * a)⁻¹ u) J
  have hstep : ∀ j, 0 ≤ stepLen t C₁ (2 * a)⁻¹ u j := fun j => by
    unfold stepLen stageLen; positivity
  have hJ0 : 0 ≤ stageLen t J := by unfold stageLen; positivity
  have hsum : ∑ i ∈ Finset.range K, ((ls i : Time) : ℝ) = t - stageLen t J := by
    simp only [ls, l, Real.coe_toNNReal _ (hstep _)]
    rw [sum_stages hm (fun j => stepLen t C₁ (2 * a)⁻¹ u j) J, ← stages_used t J]
    exact Finset.sum_congr rfl fun j _ => stage_fill hC₁ hk0 hu t j
  have hfit : ∑ i ∈ Finset.range K, ls i ≤ top := by
    rw [← NNReal.coe_le_coe, NNReal.coe_sum, hsum]; linarith
  have hls : ∀ k < K, t₁ ≤ ((ls k : Time) : ℝ) := fun k hk => by
    simp only [ls, l, Real.coe_toNNReal _ (hstep _)]
    exact (le_max_right _ _).trans (hJw _ (stageOf_lt hm hk))
  have hFs : ∀ k < K, guardSel F t₁ (l (stageOf hm k)) = F (ls k) := fun k hk => by
    simp only [guardSel, ls, hls k hk, ↓reduceIte]
  have hend : stepEnd top ls K = s + Real.toNNReal (stageLen t J) := by
    rw [← NNReal.coe_inj, stepEnd, NNReal.coe_sub hfit, NNReal.coe_sum, hsum, NNReal.coe_add,
      Real.coe_toNNReal _ hJ0]
    linarith
  have hroutes := walk_routes_ae (y := fun _ => (y : ℝ)) (x₀ := x)
    (Ls := fun k => ((ls k : Time) : ℝ) * v) h hS K hfit hFs hls
  refine le_trans (measure_mono_ae ?_) hP
  filter_upwards [hroutes] with q hq hbad
  intro hgood
  apply hbad
  obtain ⟨⟨-, hcost⟩, cs2, r2, hR2, hr2⟩ := hgood
  obtain ⟨cs1, r1, hR1, hr1⟩ := hq
  rw [hend] at hR1
  have hle1 : s ≤ s + Real.toNNReal (stageLen t J) := le_self_add
  have hle2 : s + Real.toNNReal (stageLen t J) ≤ top := by
    rw [← hend]; exact tsub_le_self
  refine ⟨cs1 ++ cs2, r2 + r1, join_route hle1 hle2 hR1 hR2, ?_⟩
  have hLs : ∑ i ∈ Finset.range K, ((ls i : Time) : ℝ) * v = v * (t - stageLen t J) := by
    rw [← Finset.sum_mul, hsum, mul_comm]
  have hc' : (walkG (fun k => guardSel F t₁ (l (stageOf hm k))) (fun _ => (y : ℝ)) x
      (fun k => ((ls k : Time) : ℝ) * v) (cut top ls) K
      (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i)).2 ≤
      K₂ * B t * u ^ (2 * a)⁻¹ := hcost
  rw [hLs] at hr1
  push_cast
  have : (0 : ℝ) ≤ r2 := by exact_mod_cast hr2
  linarith

end Probability

end TetrominoDeposition.Ring.Join
