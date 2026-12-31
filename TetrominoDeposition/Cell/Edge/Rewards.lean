/-
Le Chen. The edge chord, module 10 (paired flat winners), part 11: E:power-edge-rewards (Book,
Chapter 14): uniformly in n and r large, E|y_n| ≤ C(1 + A + n δ_r/M_r).

The windows. N windows of duration r are read on one film, newest first: window j is the film
over [s + (N − 1 − j) r, s + (N − j) r] (`winsAt`), so the paths start at the top s + N r and
step j ends at the cut s + (N − j) r (`cutT`). Stated at s = 0 (`pwins`).

The age. The book runs the n intervals forwards from an independent profile f_U, U uniform on [0,
H], and lets H → ∞. Here U is uniform on the grid {0, r, …, (n' − 1) r}: the age is the cut s = k r
below the windows, and E over U is the average over k < n'. The paths and their flat rewards do not
depend on the age in law (`lhs_eq`, by `late_mp`), so the average is taken on the right side only,
and n' → ∞ at fixed n, r, T.

The proof. Telescoping the heights along both paths up to the stopping step τ ∧ n gives,
pathwise, |D_n| ≤ |top| + |difference at the cut τ ∧ n| + Σ excesses (`path_bound`), each
excess h'(x) − h(Z) − F ≥ 0 (`exc_nonneg`). The top and each cut are bounded with
E:power-edge-age (`age_film`) at offsets (N − j) r: the event {τ ∧ n = j} and the sites at
that cut are read on the film after the cut, the profile there on the film before it
(`bot_mean`). The sum over the cut is 1 + E x_n = 1 + x_0, since x is a martingale
(`step_zero`) and the order is kept. The excesses have mean m(t + r) − m(t) − m(r)
(`exc_mean`), and averaged over the age grid they tend to δ_r = r v − E f_r(0) (`drift_film`).
-/
module

public import TetrominoDeposition.Cell.Edge.RewardsTools

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Cell.Edge

open Graphical Chord

/-! ### The windows on one film -/

section Windows

/-- The start of window j above the age: (N − 1 − j) r. -/
def tau (r : Time) (N j : ℕ) : Time := ((N - 1 - j : ℕ) : ℝ≥0) * r

/-- The cut after j steps: s + (N − j) r. -/
def cutT (r : Time) (N : ℕ) (s : Time) (j : ℕ) : Time := s + ((N - j : ℕ) : ℝ≥0) * r

/-- Window j of N windows of duration r above the age s, newest first. -/
def winsAt (r : Time) (N : ℕ) (s : Time) (f : Film) (j : ℕ) : Film :=
  excerpt (s + tau r N j) r f

/-- The N windows of duration r of a film, newest first: window j is the film over
[(N − 1 − j) r, (N − j) r]. -/
abbrev pwins (r : Time) (N : ℕ) (f : Film) : ℕ → Film := winsAt r N 0 f

/-- The windows before step j, read on the film after the cut j. -/
def gwin (r : Time) (j : ℕ) (G : Film) (i : ℕ) : Film :=
  excerpt (((j - 1 - i : ℕ) : ℝ≥0) * r) r G

/-- The reward coordinate y = β D / M of a state. -/
def ys (β M : ℝ) (s : PState) : ℝ := β * s.2.2 / M

lemma cutT_succ (r : Time) (N : ℕ) (s : Time) {j : ℕ} (hj : j < N) :
    cutT r N s (j + 1) = s + tau r N j := by
  unfold cutT tau
  rw [show N - (j + 1) = N - 1 - j by omega]

lemma cutT_eq (r : Time) (N : ℕ) (s : Time) {j : ℕ} (hj : j < N) :
    cutT r N s j = s + tau r N j + r := by
  unfold cutT tau
  rw [show N - j = (N - 1 - j) + 1 by omega]
  push_cast
  ring

lemma winsAt_fac (r : Time) (N : ℕ) (s : Time) (f : Film) {i j : ℕ} (hij : i < j) (hjN : j ≤ N) :
    winsAt r N s f i = gwin r j (late (cutT r N s j) f) i := by
  unfold winsAt gwin excerpt
  rw [late_add]
  congr 2
  unfold tau cutT
  rw [show N - 1 - i = (N - j) + (j - 1 - i) by omega]
  push_cast
  ring

lemma chain_fac (r : Time) (A : ℝ) (s₀ : PState) (c : ℕ → Bool) (N : ℕ) (s : Time) (f : Film)
    {i j : ℕ} (hij : i ≤ j) (hjN : j ≤ N) :
    pchain r A s₀ (winsAt r N s f) c i = pchain r A s₀ (gwin r j (late (cutT r N s j) f)) c i :=
  pchain_wins r A s₀ c fun _ hi' => winsAt_fac r N s f (by omega) hjN

lemma gwin_meas (r : Time) (j i : ℕ) : Measurable fun G => gwin r j G i := by
  have h := (early_meas r).comp (late_meas (((j - 1 - i : ℕ) : ℝ≥0) * r))
  exact h

lemma ych_meas (r : Time) (A : ℝ) (s₀ : PState) (c : ℕ → Bool) (j i : ℕ) :
    Measurable fun G => pchain r A s₀ (gwin r j G) c i := by
  have h := pchain_meas (Ω := Film) (W := fun i G => gwin r j G i) (fun i => gwin_meas r j i)
    r A s₀ c i
  exact h

lemma winsAt_meas (r : Time) (N : ℕ) (s : Time) (i : ℕ) : Measurable fun f => winsAt r N s f i := by
  have h := (early_meas r).comp (late_meas (s + tau r N i))
  exact h

lemma xch_meas (r : Time) (A : ℝ) (s₀ : PState) (c : ℕ → Bool) (N : ℕ) (s : Time) (i : ℕ) :
    Measurable fun f => pchain r A s₀ (winsAt r N s f) c i := by
  have h := pchain_meas (Ω := Film) (W := fun i f => winsAt r N s f i)
    (fun i => winsAt_meas r N s i) r A s₀ c i
  exact h

lemma dsite_meas : Measurable fun s : PState => s.2.1 - s.1 := by
  have h := (measurable_of_countable fun z : ℤ × ℤ => z.2 - z.1).comp
    (measurable_fst.prodMk measurable_snd.fst : Measurable fun s : PState => (s.1, s.2.1))
  exact h

/-- The event τ ∧ n = j as a set of films after the cut j. -/
def evSet (r : Time) (A : ℝ) (s₀ : PState) (c : ℕ → Bool) (n j : ℕ) : Set Film :=
  {G | evX r A s₀ (gwin r j G) c n j}

lemma evSet_meas (r : Time) (A : ℝ) (s₀ : PState) (c : ℕ → Bool) (n j : ℕ) :
    MeasurableSet (evSet r A s₀ c n j) := by
  have hf : ∀ i, Measurable fun G => pchain r A s₀ (gwin r j G) c i ∈ frozen r A := fun i =>
    measurableSet_setOfPred.mp (ych_meas r A s₀ c j i (frozen_meas r A))
  refine measurableSet_setOfPred.mpr ?_
  unfold evX
  exact (Measurable.forall fun i => (measurable_const).imp (hf i).not).and
    ((measurable_const).or (hf j))

/-- The event that step j is active, as a set of films after the cut j. -/
def actSet (r : Time) (A : ℝ) (s₀ : PState) (c : ℕ → Bool) (j : ℕ) : Set Film :=
  {G | pchain r A s₀ (gwin r j G) c j ∉ frozen r A}

lemma actSet_meas (r : Time) (A : ℝ) (s₀ : PState) (c : ℕ → Bool) (j : ℕ) :
    MeasurableSet (actSet r A s₀ c j) :=
  (ych_meas r A s₀ c j j (frozen_meas r A)).compl

lemma ind_le (S : Set Film) (G : Film) : |S.indicator (1 : Film → ℝ) G| ≤ 1 := by
  by_cases h : G ∈ S
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

lemma ev_fac (r : Time) (A : ℝ) (s₀ : PState) (c : ℕ → Bool) (N n : ℕ) (s : Time) (f : Film)
    {j : ℕ} (hjN : j ≤ N) :
    evX r A s₀ (winsAt r N s f) c n j ↔ evX r A s₀ (gwin r j (late (cutT r N s j) f)) c n j := by
  have e : ∀ i ≤ j, pchain r A s₀ (winsAt r N s f) c i =
      pchain r A s₀ (gwin r j (late (cutT r N s j) f)) c i :=
    fun i hi => chain_fac r A s₀ c N s f hi hjN
  unfold evX
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [← e i hi.le]; exact h1 i hi
    · rw [← e j le_rfl]; exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [e i hi.le]; exact h1 i hi
    · rw [e j le_rfl]; exact h2

end Windows

/-! ### The terms at one age -/

section Terms

open Classical

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

lemma ready_all (hcρ : MarkedClocks α ρ frames flags) (r : Time) (N : ℕ) (s : Time) :
    ∀ᵐ f ∂ρ, readyFilm f ∧ ∀ i : ℕ, readyFilm (late (s + tau r N i) f) := by
  have h : ∀ i : ℕ, ∀ᵐ f ∂ρ, readyFilm (late (s + tau r N i) f) := fun i =>
    (late_mp hcρ (s + tau r N i)).quasiMeasurePreserving.ae (film_ready hcρ)
  filter_upwards [film_ready hcρ, ae_all_iff.2 h] with f h1 h2 using ⟨h1, h2⟩

lemma exS_eq (r : Time) (c : ℕ → Bool) (N : ℕ) (s : Time) (f : Film) {i : ℕ} (hi : i < N)
    (x : ℤ) :
    exS r (winsAt r N s f) c (fun j x => prof (cutT r N s j) x f) i x =
      exc r (c i) (s + tau r N i) f x := by
  simp only [exS, exc, winsAt]
  rw [cutT_eq r N s hi, cutT_succ r N s hi]

/-- An excess term of the bound has mean m(cut i) − m(cut (i + 1)) − m(r). -/
lemma exc_term (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) (r : Time) (A : ℝ)
    (s₀ : PState) (c : ℕ → Bool) (N : ℕ) (s : Time) {i : ℕ} (hi : i < N) {sel : PState → ℤ}
    (hsel : Measurable sel) :
    Integrable (fun f => exS r (winsAt r N s f) c (fun j x => prof (cutT r N s j) x f) i
        (sel (pchain r A s₀ (winsAt r N s f) c i))) ρ ∧
      ∫ f, exS r (winsAt r N s f) c (fun j x => prof (cutT r N s j) x f) i
          (sel (pchain r A s₀ (winsAt r N s f) c i)) ∂ρ =
        ∫ f, prof (cutT r N s i) 0 f ∂ρ - ∫ f, prof (cutT r N s (i + 1)) 0 f ∂ρ -
          ∫ f, prof r 0 f ∂ρ := by
  have hK : Measurable fun G => sel (pchain r A s₀ (gwin r i G) c i) :=
    hsel.comp (ych_meas r A s₀ c i i)
  have e : (fun f => exS r (winsAt r N s f) c (fun j x => prof (cutT r N s j) x f) i
      (sel (pchain r A s₀ (winsAt r N s f) c i))) =
      fun f => exc r (c i) (s + tau r N i) f
        ((fun G => sel (pchain r A s₀ (gwin r i G) c i)) (late (s + tau r N i + r) f)) := by
    funext f
    rw [exS_eq r c N s f hi, chain_fac r A s₀ c N s f (le_refl i) hi.le, cutT_eq r N s hi]
  rw [e]
  obtain ⟨i1, i2⟩ := exc_mean hcρ hα r (c i) (s + tau r N i) hK
  refine ⟨i1, ?_⟩
  rw [i2, ← cutT_eq r N s hi, ← cutT_succ r N s hi]

/-- The term at the cut j of the bound, with the event τ ∧ n = j. -/
lemma bot_term (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) (r : Time) (A : ℝ)
    (s₀ : PState) (c : ℕ → Bool) {N n : ℕ} (hn : n ≤ N) (s : Time) {j : ℕ} (hj : j ≤ n) :
    Integrable (fun f => if evX r A s₀ (winsAt r N s f) c n j then
        |prof (cutT r N s j) (pchain r A s₀ (winsAt r N s f) c j).2.1 f -
          prof (cutT r N s j) (pchain r A s₀ (winsAt r N s f) c j).1 f| else 0) ρ ∧
      ∫ f, (if evX r A s₀ (winsAt r N s f) c n j then
        |prof (cutT r N s j) (pchain r A s₀ (winsAt r N s f) c j).2.1 f -
          prof (cutT r N s j) (pchain r A s₀ (winsAt r N s f) c j).1 f| else 0) ∂ρ =
        ∫ G, (evSet r A s₀ c n j).indicator 1 G * gap ρ (cutT r N s j)
          ((pchain r A s₀ (gwin r j G) c j).2.1 - (pchain r A s₀ (gwin r j G) c j).1) ∂ρ := by
  have hjN : j ≤ N := hj.trans hn
  have hψ : Measurable ((evSet r A s₀ c n j).indicator (1 : Film → ℝ)) :=
    measurable_const.indicator (evSet_meas r A s₀ c n j)
  have hB : Measurable fun G => (pchain r A s₀ (gwin r j G) c j).2.1 :=
    measurable_snd.fst.comp (ych_meas r A s₀ c j j)
  have hA : Measurable fun G => (pchain r A s₀ (gwin r j G) c j).1 :=
    measurable_fst.comp (ych_meas r A s₀ c j j)
  have e : (fun f => if evX r A s₀ (winsAt r N s f) c n j then
      |prof (cutT r N s j) (pchain r A s₀ (winsAt r N s f) c j).2.1 f -
        prof (cutT r N s j) (pchain r A s₀ (winsAt r N s f) c j).1 f| else 0) =
      fun f => (evSet r A s₀ c n j).indicator 1 (late (cutT r N s j) f) *
        |prof (cutT r N s j) ((fun G => (pchain r A s₀ (gwin r j G) c j).2.1) (late (cutT r N s j) f)) f -
          prof (cutT r N s j) ((fun G => (pchain r A s₀ (gwin r j G) c j).1) (late (cutT r N s j) f)) f| := by
    funext f
    rw [chain_fac r A s₀ c N s f (le_refl j) hjN]
    by_cases hev : evX r A s₀ (winsAt r N s f) c n j
    · have hm : late (cutT r N s j) f ∈ evSet r A s₀ c n j := (ev_fac r A s₀ c N n s f hjN).1 hev
      simp only [hev, ↓reduceIte, Set.indicator_of_mem hm, Pi.one_apply, one_mul]
    · have hm : late (cutT r N s j) f ∉ evSet r A s₀ c n j := fun h => hev ((ev_fac r A s₀ c N n s f hjN).2 h)
      simp only [hev, ↓reduceIte, Set.indicator_of_notMem hm, zero_mul]
  have h := bot_mean hcρ hα (cutT r N s j) hψ (ind_le _) hA hB
  rw [e]
  exact h

/-- A step term of the separation has mean zero. -/
lemma step_term (hcρ : MarkedClocks α ρ frames flags) {r : Time} (h1 : 1 ≤ (r:ℝ)) (A : ℝ)
    (s₀ : PState) (c : ℕ → Bool) (N : ℕ) (s : Time) {j : ℕ} (hj : j < N) :
    Integrable (fun f => if pchain r A s₀ (winsAt r N s f) c j ∈ frozen r A then 0 else
        (dpos (c j) r (winsAt r N s f j) (pchain r A s₀ (winsAt r N s f) c j).1
          (pchain r A s₀ (winsAt r N s f) c j).2.1 : ℝ)) ρ ∧
      ∫ f, (if pchain r A s₀ (winsAt r N s f) c j ∈ frozen r A then 0 else
        (dpos (c j) r (winsAt r N s f j) (pchain r A s₀ (winsAt r N s f) c j).1
          (pchain r A s₀ (winsAt r N s f) c j).2.1 : ℝ)) ∂ρ = 0 := by
  have hψ : Measurable ((actSet r A s₀ c j).indicator (1 : Film → ℝ)) :=
    measurable_const.indicator (actSet_meas r A s₀ c j)
  have hB : Measurable fun G => (pchain r A s₀ (gwin r j G) c j).2.1 :=
    measurable_snd.fst.comp (ych_meas r A s₀ c j j)
  have hA : Measurable fun G => (pchain r A s₀ (gwin r j G) c j).1 :=
    measurable_fst.comp (ych_meas r A s₀ c j j)
  have e : (fun f => if pchain r A s₀ (winsAt r N s f) c j ∈ frozen r A then 0 else
      (dpos (c j) r (winsAt r N s f j) (pchain r A s₀ (winsAt r N s f) c j).1
        (pchain r A s₀ (winsAt r N s f) c j).2.1 : ℝ)) =
      fun f => (actSet r A s₀ c j).indicator 1 (late (s + tau r N j + r) f) *
        (dpos (c j) r (excerpt (s + tau r N j) r f) ((fun G => (pchain r A s₀ (gwin r j G) c j).1) (late (s + tau r N j + r) f))
          ((fun G => (pchain r A s₀ (gwin r j G) c j).2.1) (late (s + tau r N j + r) f)) : ℝ) := by
    funext f
    rw [chain_fac r A s₀ c N s f (le_refl j) hj.le, cutT_eq r N s hj]
    by_cases hfz : pchain r A s₀ (gwin r j (late (s + tau r N j + r) f)) c j ∈ frozen r A
    · have hm : late (s + tau r N j + r) f ∉ actSet r A s₀ c j := fun h => h hfz
      simp only [hfz, ↓reduceIte, Set.indicator_of_notMem hm, zero_mul]
    · have hm : late (s + tau r N j + r) f ∈ actSet r A s₀ c j := hfz
      simp only [hfz, ↓reduceIte, Set.indicator_of_mem hm, Pi.one_apply, one_mul]
      rfl
  have h := step_zero hcρ h1 (c j) (s + tau r N j) hψ (ind_le _) hA hB
  rw [e]
  exact h

/-- x is a martingale: the separation has the initial mean at every step. -/
lemma dgap (hcρ : MarkedClocks α ρ frames flags) {r : Time} (h1 : 1 ≤ (r:ℝ)) (A : ℝ)
    (s₀ : PState) (c : ℕ → Bool) (N : ℕ) (s : Time) {j : ℕ} (hj : j ≤ N) :
    Integrable (fun f => (((pchain r A s₀ (winsAt r N s f) c j).2.1 -
        (pchain r A s₀ (winsAt r N s f) c j).1 : ℤ) : ℝ)) ρ ∧
      ∫ f, (((pchain r A s₀ (winsAt r N s f) c j).2.1 -
        (pchain r A s₀ (winsAt r N s f) c j).1 : ℤ) : ℝ) ∂ρ = ((s₀.2.1 - s₀.1 : ℤ) : ℝ) := by
  have e : (fun f => (((pchain r A s₀ (winsAt r N s f) c j).2.1 -
      (pchain r A s₀ (winsAt r N s f) c j).1 : ℤ) : ℝ)) = fun f =>
      ((s₀.2.1 - s₀.1 : ℤ) : ℝ) + ∑ i ∈ range j,
        (if pchain r A s₀ (winsAt r N s f) c i ∈ frozen r A then 0 else
          (dpos (c i) r (winsAt r N s f i) (pchain r A s₀ (winsAt r N s f) c i).1
            (pchain r A s₀ (winsAt r N s f) c i).2.1 : ℝ)) :=
    funext fun f => pchain_gap_sum r A s₀ (winsAt r N s f) c j
  have hi : ∀ i ∈ range j, Integrable (fun f =>
      if pchain r A s₀ (winsAt r N s f) c i ∈ frozen r A then 0 else
        (dpos (c i) r (winsAt r N s f i) (pchain r A s₀ (winsAt r N s f) c i).1
          (pchain r A s₀ (winsAt r N s f) c i).2.1 : ℝ)) ρ := fun i hi' =>
    (step_term hcρ h1 A s₀ c N s (lt_of_lt_of_le (mem_range.mp hi') hj)).1
  rw [e]
  refine ⟨(integrable_const _).add (integrable_finsetSum _ hi), ?_⟩
  rw [integral_add (integrable_const _) (integrable_finsetSum _ hi), integral_finsetSum _ hi]
  simp only [integral_const, probReal_univ, one_smul]
  rw [sum_eq_zero fun i hi' =>
    (step_term hcρ h1 A s₀ c N s (lt_of_lt_of_le (mem_range.mp hi') hj)).2, add_zero]

/-- Order is kept at every cut, almost surely. -/
lemma order_ae (hcρ : MarkedClocks α ρ frames flags) (r : Time) (A : ℝ) (s₀ : PState)
    (c : ℕ → Bool) (N n : ℕ) (s : Time) (h0 : s₀.1 ≤ s₀.2.1) :
    ∀ᵐ f ∂ρ, ∀ j ≤ n, (pchain r A s₀ (winsAt r N s f) c j).1 ≤
      (pchain r A s₀ (winsAt r N s f) c j).2.1 := by
  filter_upwards [ready_all hcρ r N s] with f hf
  exact pchain_order r A s₀ (winsAt r N s f) c n
    (fun j _ a b hab => order_kept (hf.2 j) (c j) r hab) h0

/-- Back from the film after the cut j to the film. -/
lemma back_eq (r : Time) (A : ℝ) (s₀ : PState)
    (c : ℕ → Bool) {N n : ℕ} (hn : n ≤ N) (s : Time) {j : ℕ} (hj : j ≤ n) (g : PState → ℝ) :
    (fun f => if evX r A s₀ (winsAt r N s f) c n j then
        g (pchain r A s₀ (winsAt r N s f) c j) else 0) =
      (fun G => (evSet r A s₀ c n j).indicator 1 G * g (pchain r A s₀ (gwin r j G) c j)) ∘
        late (cutT r N s j) := by
  have hjN : j ≤ N := hj.trans hn
  funext f
  simp only [Function.comp_apply]
  rw [chain_fac r A s₀ c N s f (le_refl j) hjN]
  by_cases hev : evX r A s₀ (winsAt r N s f) c n j
  · have hm : late (cutT r N s j) f ∈ evSet r A s₀ c n j := (ev_fac r A s₀ c N n s f hjN).1 hev
    simp only [hev, ↓reduceIte, Set.indicator_of_mem hm, Pi.one_apply, one_mul]
  · have hm : late (cutT r N s j) f ∉ evSet r A s₀ c n j :=
      fun h => hev ((ev_fac r A s₀ c N n s f hjN).2 h)
    simp only [hev, ↓reduceIte, Set.indicator_of_notMem hm, zero_mul]

lemma back_meas (r : Time) (A : ℝ) (s₀ : PState) (c : ℕ → Bool) (n j : ℕ) {g : PState → ℝ}
    (hg : Measurable g) :
    Measurable fun G => (evSet r A s₀ c n j).indicator (1 : Film → ℝ) G *
      g (pchain r A s₀ (gwin r j G) c j) :=
  (measurable_const.indicator (evSet_meas r A s₀ c n j)).mul (hg.comp (ych_meas r A s₀ c j j))

/-- The law of the paths does not depend on the age. -/
lemma lhs_eq (hcρ : MarkedClocks α ρ frames flags) (r : Time) (A : ℝ) (s₀ : PState)
    (c : ℕ → Bool) {N n : ℕ} (hn : n ≤ N) (s : Time) :
    ∫ f, |(pchain r A s₀ (winsAt r N s f) c n).2.2| ∂ρ =
      ∫ G, |(pchain r A s₀ (gwin r n G) c n).2.2| ∂ρ := by
  have hm : Measurable fun G => |(pchain r A s₀ (gwin r n G) c n).2.2| :=
    continuous_abs.measurable.comp (measurable_snd.snd.comp (ych_meas r A s₀ c n n))
  have e : (fun f => |(pchain r A s₀ (winsAt r N s f) c n).2.2|) =
      (fun G => |(pchain r A s₀ (gwin r n G) c n).2.2|) ∘ late (cutT r N s n) := by
    funext f
    simp only [Function.comp_apply]
    rw [chain_fac r A s₀ c N s f (le_refl n) hn]
  rw [e]
  exact mp_integral (late_mp hcρ (cutT r N s n)) hm

/-- The top difference of the bound. -/
def topF (r : Time) (N : ℕ) (s : Time) (s₀ : PState) (f : Film) : ℝ :=
  |prof (cutT r N s 0) s₀.2.1 f - prof (cutT r N s 0) s₀.1 f|

/-- The difference at the cut j, on the event τ ∧ n = j. -/
def botF (r : Time) (A : ℝ) (s₀ : PState) (c : ℕ → Bool) (N n : ℕ) (s : Time) (j : ℕ)
    (f : Film) : ℝ :=
  if evX r A s₀ (winsAt r N s f) c n j then
    |prof (cutT r N s j) (pchain r A s₀ (winsAt r N s f) c j).2.1 f -
      prof (cutT r N s j) (pchain r A s₀ (winsAt r N s f) c j).1 f| else 0

/-- One excess along a path, at the site `sel` of its state. -/
def exF (r : Time) (A : ℝ) (s₀ : PState) (c : ℕ → Bool) (N : ℕ) (s : Time) (sel : PState → ℤ)
    (i : ℕ) (f : Film) : ℝ :=
  exS r (winsAt r N s f) c (fun j x => prof (cutT r N s j) x f) i
    (sel (pchain r A s₀ (winsAt r N s f) c i))

/-- The pathwise bound, almost surely. -/
lemma path_ae (hcρ : MarkedClocks α ρ frames flags) (r : Time) (A : ℝ)
    (s₀ : PState) (h0 : s₀.2.2 = 0) (c : ℕ → Bool) {N n : ℕ} (hn : n ≤ N) (s : Time) :
    ∀ᵐ f ∂ρ, |(pchain r A s₀ (winsAt r N s f) c n).2.2| ≤ topF r N s s₀ f +
      ∑ j ∈ range (n + 1), botF r A s₀ c N n s j f +
      ∑ i ∈ range n, (exF r A s₀ c N s (fun z => z.2.1) i f + exF r A s₀ c N s (fun z => z.1) i f) := by
  filter_upwards [ready_all hcρ r N s] with f hf
  have hex : ∀ i < n, 0 ≤ exS r (winsAt r N s f) c (fun j x => prof (cutT r N s j) x f) i
      (pchain r A s₀ (winsAt r N s f) c i).1 ∧
      0 ≤ exS r (winsAt r N s f) c (fun j x => prof (cutT r N s j) x f) i
      (pchain r A s₀ (winsAt r N s f) c i).2.1 := by
    intro i hi
    have hiN : i < N := lt_of_lt_of_le hi hn
    rw [exS_eq r c N s f hiN, exS_eq r c N s f hiN]
    exact ⟨exc_nonneg hf.1 (hf.2 i) r (c i) _, exc_nonneg hf.1 (hf.2 i) r (c i) _⟩
  have h := path_bound r A s₀ (winsAt r N s f) c (fun j x => prof (cutT r N s j) x f) h0 n hex
  unfold topF botF exF
  exact h

/-- The bound at one age s: E|D_n| is at most the mean top difference, the cut terms, and twice
the mean excesses. -/
theorem age_step (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) (r : Time) (A : ℝ)
    (s₀ : PState) (h0 : s₀.2.2 = 0) (c : ℕ → Bool) {N n : ℕ} (hn : n ≤ N) (s : Time) :
    ∫ f, |(pchain r A s₀ (winsAt r N s f) c n).2.2| ∂ρ ≤
      gap ρ (cutT r N s 0) (s₀.2.1 - s₀.1) +
        ∑ j ∈ range (n + 1), ∫ G, (evSet r A s₀ c n j).indicator 1 G * gap ρ (cutT r N s j)
          ((pchain r A s₀ (gwin r j G) c j).2.1 - (pchain r A s₀ (gwin r j G) c j).1) ∂ρ +
        ∑ i ∈ range n, 2 * (∫ f, prof (cutT r N s i) 0 f ∂ρ -
          ∫ f, prof (cutT r N s (i + 1)) 0 f ∂ρ - ∫ f, prof r 0 f ∂ρ) := by
  have hpt := path_ae hcρ r A s₀ h0 c hn s
  have iT : Integrable (topF r N s s₀) ρ :=
    ((prof_int hcρ hα _ _).sub (prof_int hcρ hα _ _)).abs
  have mT : ∫ f, topF r N s s₀ f ∂ρ = gap ρ (cutT r N s 0) (s₀.2.1 - s₀.1) :=
    prof_diff hcρ (cutT r N s 0) s₀.2.1 s₀.1
  have hB : ∀ j ∈ range (n + 1), Integrable (botF r A s₀ c N n s j) ρ ∧
      ∫ f, botF r A s₀ c N n s j f ∂ρ = ∫ G, (evSet r A s₀ c n j).indicator 1 G *
        gap ρ (cutT r N s j)
          ((pchain r A s₀ (gwin r j G) c j).2.1 - (pchain r A s₀ (gwin r j G) c j).1) ∂ρ :=
    fun j hj => bot_term hcρ hα r A s₀ c hn s (Nat.lt_succ_iff.mp (mem_range.mp hj))
  have iB : ∀ j ∈ range (n + 1), Integrable (botF r A s₀ c N n s j) ρ := fun j hj => (hB j hj).1
  have hE : ∀ sel : PState → ℤ, Measurable sel → ∀ i ∈ range n,
      Integrable (exF r A s₀ c N s sel i) ρ ∧ ∫ f, exF r A s₀ c N s sel i f ∂ρ =
        ∫ f, prof (cutT r N s i) 0 f ∂ρ - ∫ f, prof (cutT r N s (i + 1)) 0 f ∂ρ -
          ∫ f, prof r 0 f ∂ρ := fun sel hsel i hi =>
    exc_term hcρ hα r A s₀ c N s (lt_of_lt_of_le (mem_range.mp hi) hn) hsel
  have hEb := hE (fun z => z.2.1) measurable_snd.fst
  have hEa := hE (fun z => z.1) measurable_fst
  have iE : ∀ i ∈ range n, Integrable (fun f => exF r A s₀ c N s (fun z => z.2.1) i f +
      exF r A s₀ c N s (fun z => z.1) i f) ρ := fun i hi => (hEb i hi).1.add (hEa i hi).1
  have iS1 : Integrable (fun f => topF r N s s₀ f + ∑ j ∈ range (n + 1), botF r A s₀ c N n s j f)
      ρ := iT.add (integrable_finsetSum _ iB)
  have iS2 : Integrable (fun f => ∑ i ∈ range n, (exF r A s₀ c N s (fun z => z.2.1) i f +
      exF r A s₀ c N s (fun z => z.1) i f)) ρ := integrable_finsetSum _ iE
  have iR : Integrable (fun f => (topF r N s s₀ f + ∑ j ∈ range (n + 1), botF r A s₀ c N n s j f) +
      ∑ i ∈ range n, (exF r A s₀ c N s (fun z => z.2.1) i f +
        exF r A s₀ c N s (fun z => z.1) i f)) ρ := iS1.add iS2
  have hDm : Measurable fun f => |(pchain r A s₀ (winsAt r N s f) c n).2.2| :=
    continuous_abs.measurable.comp (measurable_snd.snd.comp (xch_meas r A s₀ c N s n))
  have iD : Integrable (fun f => |(pchain r A s₀ (winsAt r N s f) c n).2.2|) ρ :=
    iR.mono' hDm.aestronglyMeasurable (by
      filter_upwards [hpt] with f hf
      rw [Real.norm_eq_abs, abs_abs]; exact hf)
  have h := integral_mono_ae iD iR hpt
  have e1 : ∫ f, ((topF r N s s₀ f + ∑ j ∈ range (n + 1), botF r A s₀ c N n s j f) +
      ∑ i ∈ range n, (exF r A s₀ c N s (fun z => z.2.1) i f +
        exF r A s₀ c N s (fun z => z.1) i f)) ∂ρ =
      (∫ f, topF r N s s₀ f ∂ρ + ∑ j ∈ range (n + 1), ∫ f, botF r A s₀ c N n s j f ∂ρ) +
        ∑ i ∈ range n, ((∫ f, exF r A s₀ c N s (fun z => z.2.1) i f ∂ρ) +
          ∫ f, exF r A s₀ c N s (fun z => z.1) i f ∂ρ) := by
    rw [integral_add iS1 iS2, integral_add iT (integrable_finsetSum _ iB),
      integral_finsetSum _ iB, integral_finsetSum _ iE]
    congr 1
    exact sum_congr rfl fun i hi => integral_add (hEb i hi).1 (hEa i hi).1
  rw [e1, mT] at h
  refine h.trans (le_of_eq ?_)
  rw [sum_congr rfl fun j hj => (hB j hj).2]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [(hEb i hi).2, (hEa i hi).2]
  ring

end Terms

/-! ### The age average and E:power-edge-rewards -/

section Rewards

open Classical

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

lemma cutT_age (r : Time) (N j k : ℕ) :
    cutT r N ((k : ℝ≥0) * r) j = age (((N - j : ℕ) : ℝ≥0) * r) r k := by
  simp only [cutT, age]
  ring

lemma cutT_age_succ (r : Time) {N i : ℕ} (hi : i < N) (k : ℕ) :
    cutT r N ((k : ℝ≥0) * r) (i + 1) = age (tau r N i) r k := by
  rw [cutT_succ r N _ hi]
  simp only [age]
  ring

lemma cutT_age_self (r : Time) {N i : ℕ} (hi : i < N) (k : ℕ) :
    cutT r N ((k : ℝ≥0) * r) i = age (tau r N i) r (k + 1) := by
  rw [cutT_eq r N _ hi]
  simp only [age]
  push_cast
  ring

lemma gap_le (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) (u : Time) (d : ℤ) :
    gap ρ u d ≤ 2 * ∫ f, |prof u 0 f| ∂ρ := by
  unfold gap
  have i1 := (prof_int hcρ hα u d).abs
  have i0 := (prof_int hcρ hα u 0).abs
  calc ∫ f, |prof u d f - prof u 0 f| ∂ρ ≤ ∫ f, (|prof u d f| + |prof u 0 f|) ∂ρ :=
        integral_mono ((prof_int hcρ hα u d).sub (prof_int hcρ hα u 0)).abs (i1.add i0)
          fun f => abs_sub_le_add _ _
    _ = (∫ f, |prof u d f| ∂ρ) + ∫ f, |prof u 0 f| ∂ρ := integral_add i1 i0
    _ = 2 * ∫ f, |prof u 0 f| ∂ρ := by rw [prof_abs_mean hcρ u d]; ring

/-- The weight 1 + x at a state, x = (b − a)/r. -/
def wt (r : Time) (z : PState) : ℝ := 1 + |((z.2.1 - z.1 : ℤ) : ℝ)| / r

lemma wt_meas (r : Time) : Measurable (wt r) := by
  have h := (measurable_of_countable fun d : ℤ => 1 + |(d : ℝ)| / r).comp dsite_meas
  exact h

lemma wt_nn (r : Time) (z : PState) : 0 ≤ wt r z := by
  unfold wt; positivity

/-- A cut term, read on the film after the cut, is integrable: the mean absolute difference is
bounded at a fixed time. -/
lemma bot_int (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) (r : Time) (A : ℝ)
    (s₀ : PState) (c : ℕ → Bool) (n j : ℕ) (u : Time) :
    Integrable (fun G => (evSet r A s₀ c n j).indicator (1 : Film → ℝ) G * gap ρ u
      ((pchain r A s₀ (gwin r j G) c j).2.1 - (pchain r A s₀ (gwin r j G) c j).1)) ρ := by
  have hm : Measurable (fun G => (evSet r A s₀ c n j).indicator (1 : Film → ℝ) G * gap ρ u
      ((pchain r A s₀ (gwin r j G) c j).2.1 - (pchain r A s₀ (gwin r j G) c j).1)) := by
    have h := back_meas r A s₀ c n j (g := fun z => gap ρ u (z.2.1 - z.1))
      ((measurable_of_countable (gap ρ u)).comp dsite_meas)
    exact h
  refine (integrable_const (2 * ∫ f, |prof u 0 f| ∂ρ)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun G => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gap_nn u _)]
  calc _ ≤ 1 * (2 * ∫ f, |prof u 0 f| ∂ρ) :=
        mul_le_mul (ind_le _ G) (gap_le hcρ hα u _) (gap_nn u _) zero_le_one
    _ = _ := one_mul _

/-- The weighted event term, read on the film after the cut and on the film. -/
lemma ev_int (hcρ : MarkedClocks α ρ frames flags) {r : Time} (h1 : 1 ≤ (r:ℝ)) (A : ℝ)
    (s₀ : PState) (c : ℕ → Bool) {N n : ℕ} (hn : n ≤ N) {j : ℕ} (hj : j ≤ n) :
    Integrable (fun f => if evX r A s₀ (winsAt r N 0 f) c n j then
        wt r (pchain r A s₀ (winsAt r N 0 f) c j) else 0) ρ ∧
      Integrable (fun G => (evSet r A s₀ c n j).indicator (1 : Film → ℝ) G *
        wt r (pchain r A s₀ (gwin r j G) c j)) ρ ∧
      ∫ G, (evSet r A s₀ c n j).indicator (1 : Film → ℝ) G *
          wt r (pchain r A s₀ (gwin r j G) c j) ∂ρ =
        ∫ f, (if evX r A s₀ (winsAt r N 0 f) c n j then
          wt r (pchain r A s₀ (winsAt r N 0 f) c j) else 0) ∂ρ := by
  have hb := back_eq r A s₀ c hn 0 hj (wt r)
  have hgm := back_meas r A s₀ c n j (wt_meas r)
  have hd := (dgap hcρ h1 A s₀ c N 0 (hj.trans hn)).1
  have iF : Integrable (fun f => if evX r A s₀ (winsAt r N 0 f) c n j then
      wt r (pchain r A s₀ (winsAt r N 0 f) c j) else 0) ρ := by
    refine ((integrable_const (1:ℝ)).add (hd.abs.div_const (r:ℝ))).mono' ?_
      (ae_of_all _ fun f => ?_)
    · rw [hb]; exact (hgm.comp (late_meas _)).aestronglyMeasurable
    · by_cases hev : evX r A s₀ (winsAt r N 0 f) c n j
      · simp only [hev, ↓reduceIte]
        rw [Real.norm_eq_abs, abs_of_nonneg (wt_nn r _)]
        exact le_refl _
      · simp only [hev, ↓reduceIte, norm_zero]
        exact add_nonneg zero_le_one (div_nonneg (abs_nonneg _) (NNReal.coe_nonneg r))
  have iG : Integrable (fun G => (evSet r A s₀ c n j).indicator (1 : Film → ℝ) G *
      wt r (pchain r A s₀ (gwin r j G) c j)) ρ := by
    have h := (late_mp hcρ (cutT r N 0 j)).integrable_comp hgm.aestronglyMeasurable
    rw [← hb] at h
    exact h.1 iF
  refine ⟨iF, iG, ?_⟩
  rw [hb]
  exact (mp_integral (late_mp hcρ _) hgm).symm

/-- The sum over the cut: Σ_j E[1{τ ∧ n = j} (1 + x_j)] = 1 + E x_n = 1 + x_0. -/
lemma ev_sum (hcρ : MarkedClocks α ρ frames flags) {r : Time} (h1 : 1 ≤ (r:ℝ)) (A : ℝ)
    (s₀ : PState) (h0 : s₀.1 ≤ s₀.2.1) (c : ℕ → Bool) {N n : ℕ} (hn : n ≤ N) :
    ∑ j ∈ range (n + 1), ∫ G, (evSet r A s₀ c n j).indicator (1 : Film → ℝ) G *
        wt r (pchain r A s₀ (gwin r j G) c j) ∂ρ =
      1 + ((s₀.2.1 - s₀.1 : ℤ) : ℝ) / r := by
  have hj : ∀ j ∈ range (n + 1), j ≤ n := fun j hj => Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [sum_congr rfl fun j hj' => (ev_int hcρ h1 A s₀ c hn (hj j hj')).2.2,
    ← integral_finsetSum _ fun j hj' => (ev_int hcρ h1 A s₀ c hn (hj j hj')).1]
  have hd := dgap hcρ h1 A s₀ c N 0 hn
  have e : ∀ᵐ f ∂ρ, (∑ j ∈ range (n + 1), if evX r A s₀ (winsAt r N 0 f) c n j then
      wt r (pchain r A s₀ (winsAt r N 0 f) c j) else 0) =
      1 + (((pchain r A s₀ (winsAt r N 0 f) c n).2.1 -
        (pchain r A s₀ (winsAt r N 0 f) c n).1 : ℤ) : ℝ) / r := by
    filter_upwards [order_ae hcρ r A s₀ c N n 0 h0] with f hf
    rw [sum_ev r A s₀ (winsAt r N 0 f) c n (fun _ z => wt r z),
      ← pchain_cutJ r A s₀ (winsAt r N 0 f) c n]
    unfold wt
    rw [abs_of_nonneg]
    have h := hf n le_rfl
    exact_mod_cast sub_nonneg.mpr h
  rw [integral_congr_ae e, integral_add (integrable_const _) (hd.1.div_const _), integral_const,
    integral_div, hd.2]
  simp

/-- The cut terms averaged over the age grid, with E:power-edge-age at offset (N − j) r. -/
lemma bot_avg (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) {r : Time}
    (h1 : 1 ≤ (r:ℝ)) (A : ℝ) (s₀ : PState) (c : ℕ → Bool) {N n : ℕ} (hn : n ≤ N) {j : ℕ}
    (hj : j ≤ n) {n' : ℕ} (hpos : (0:ℝ) < n') {K : ℝ}
    (hb : ∀ x : ℤ, (∑ k ∈ range n', ∫ f, |prof (age (((N - j : ℕ) : ℝ≥0) * r) r k) x f -
        prof (age (((N - j : ℕ) : ℝ≥0) * r) r k) (0:ℤ) f| ∂ρ) / n' ≤
        K * (1 + |(x:ℝ) - ((0:ℤ):ℝ)| / r)) :
    ∑ k ∈ range n', ∫ G, (evSet r A s₀ c n j).indicator 1 G *
        gap ρ (cutT r N ((k : ℝ≥0) * r) j)
          ((pchain r A s₀ (gwin r j G) c j).2.1 - (pchain r A s₀ (gwin r j G) c j).1) ∂ρ ≤
      n' * K * ∫ G, (evSet r A s₀ c n j).indicator (1 : Film → ℝ) G *
        wt r (pchain r A s₀ (gwin r j G) c j) ∂ρ := by
  rw [← integral_finsetSum _ fun k _ => bot_int hcρ hα r A s₀ c n j _, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun k _ => bot_int hcρ hα r A s₀ c n j _)
    ((ev_int hcρ h1 A s₀ c hn hj).2.1.const_mul _) fun G => ?_
  by_cases hG : G ∈ evSet r A s₀ c n j
  · simp only [Set.indicator_of_mem hG, Pi.one_apply, one_mul, cutT_age]
    have h := hb ((pchain r A s₀ (gwin r j G) c j).2.1 - (pchain r A s₀ (gwin r j G) c j).1)
    rw [div_le_iff₀ hpos] at h
    simp only [Int.cast_zero, sub_zero] at h
    unfold wt
    calc _ ≤ _ := h
      _ = _ := by ring
  · simp only [Set.indicator_of_notMem hG, zero_mul, sum_const_zero, mul_zero, le_refl]

/-- The excesses averaged over the age grid telescope in the age. -/
lemma exc_tele (r : Time) {N n : ℕ} (hn : n ≤ N) (n' : ℕ) (m : Time → ℝ) :
    ∑ k ∈ range n', ∑ i ∈ range n, 2 * (m (cutT r N ((k : ℝ≥0) * r) i) -
        m (cutT r N ((k : ℝ≥0) * r) (i + 1)) - m r) =
      ∑ i ∈ range n, 2 * (m (age (tau r N i) r n') - m (tau r N i) - n' * m r) := by
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hiN : i < N := lt_of_lt_of_le (mem_range.mp hi) hn
  simp only [cutT_age_self r hiN, cutT_age_succ r hiN]
  rw [← mul_sum, sum_sub_distrib, sum_range_sub (fun k => m (age (tau r N i) r k)), age_zero]
  simp

/-- E:power-edge-rewards before scaling: E|D_n| ≤ 2 C M_r (1 + x_0) + 2 n δ_r, for every age
bound of the form of E:power-edge-age. -/
theorem rewards_le (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) {C r₀ : ℝ}
    (hage : ∀ r : Time, r₀ ≤ r → ∀ b : Time, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ T : ℝ, (r:ℝ) ≤ T → ∀ x y : ℤ,
        (∑ k ∈ range n, ∫ f, |prof (age b r k) x f - prof (age b r k) y f| ∂ρ) / n ≤
          C * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r *
            (1 + |(x:ℝ) - y| / r))
    {r : Time} (hr : r₀ ≤ r) (h1 : 1 ≤ (r:ℝ)) {T : ℝ} (hT : (r:ℝ) ≤ T) (A : ℝ) (s₀ : PState)
    (h0 : s₀.2.2 = 0) (hab : s₀.1 ≤ s₀.2.1) (c : ℕ → Bool) {N n : ℕ} (hn : n ≤ N) :
    ∫ f, |(pchain r A s₀ (pwins r N f) c n).2.2| ∂ρ ≤
      2 * (C * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r) *
          (1 + ((s₀.2.1 - s₀.1 : ℤ) : ℝ) / r) +
        2 * n * ((r:ℝ) * velocity ρ frames (marks ∘ flags) 0 - ∫ f, prof r 0 f ∂ρ) := by
  set K := C * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r with hK
  set d0 : ℝ := ((s₀.2.1 - s₀.1 : ℤ) : ℝ) with hd0def
  have hd0 : 0 ≤ d0 := by
    rw [hd0def]; exact_mod_cast sub_nonneg.mpr hab
  have hrpos : 0 < r := by
    have : (0:ℝ) < r := by linarith
    exact_mod_cast this
  have hev : ∀ᶠ n' : ℕ in atTop, ∀ j ∈ range (n + 1), ∀ x : ℤ,
      (∑ k ∈ range n', ∫ f, |prof (age (((N - j : ℕ) : ℝ≥0) * r) r k) x f -
        prof (age (((N - j : ℕ) : ℝ≥0) * r) r k) (0:ℤ) f| ∂ρ) / n' ≤
        K * (1 + |(x:ℝ) - ((0:ℤ):ℝ)| / r) := by
    rw [eventually_all_finset]
    intro j _
    obtain ⟨n₀, hn₀⟩ := hage r hr (((N - j : ℕ) : ℝ≥0) * r)
    exact eventually_atTop.2 ⟨n₀, fun n' hn' x => hn₀ n' hn' T hT x 0⟩
  have hlim : Tendsto (fun n' : ℕ => 2 * K * (1 + d0 / r) +
      ∑ i ∈ range n, 2 * ((∫ f, prof (age (tau r N i) r n') 0 f ∂ρ -
        ∫ f, prof (tau r N i) 0 f ∂ρ) / n' - ∫ f, prof r 0 f ∂ρ)) atTop
      (𝓝 (2 * K * (1 + d0 / r) + 2 * n * ((r:ℝ) * velocity ρ frames (marks ∘ flags) 0 -
        ∫ f, prof r 0 f ∂ρ))) := by
    have hs := tendsto_finsetSum (range n) fun i _ =>
      ((drift_film hcρ hα (tau r N i) hrpos).sub
        (tendsto_const_nhds (x := ∫ f, prof r 0 f ∂ρ))).const_mul 2
    have h2 := (tendsto_const_nhds (x := 2 * K * (1 + d0 / r))).add hs
    rw [sum_const, card_range, nsmul_eq_mul] at h2
    convert h2 using 2
    ring
  refine ge_of_tendsto hlim ?_
  filter_upwards [hev, eventually_ge_atTop 1] with n' hb hn1
  have hpos : (0:ℝ) < n' := by exact_mod_cast hn1
  have hL : ∀ k : ℕ, ∫ f, |(pchain r A s₀ (pwins r N f) c n).2.2| ∂ρ =
      ∫ f, |(pchain r A s₀ (winsAt r N ((k : ℝ≥0) * r) f) c n).2.2| ∂ρ := fun k =>
    (lhs_eq hcρ r A s₀ c hn 0).trans (lhs_eq hcρ r A s₀ c hn _).symm
  have hstep : n' * ∫ f, |(pchain r A s₀ (pwins r N f) c n).2.2| ∂ρ ≤
      ∑ k ∈ range n', (gap ρ (cutT r N ((k : ℝ≥0) * r) 0) (s₀.2.1 - s₀.1) +
        ∑ j ∈ range (n + 1), ∫ G, (evSet r A s₀ c n j).indicator 1 G *
          gap ρ (cutT r N ((k : ℝ≥0) * r) j)
            ((pchain r A s₀ (gwin r j G) c j).2.1 - (pchain r A s₀ (gwin r j G) c j).1) ∂ρ +
        ∑ i ∈ range n, 2 * (∫ f, prof (cutT r N ((k : ℝ≥0) * r) i) 0 f ∂ρ -
          ∫ f, prof (cutT r N ((k : ℝ≥0) * r) (i + 1)) 0 f ∂ρ - ∫ f, prof r 0 f ∂ρ)) := by
    calc n' * ∫ f, |(pchain r A s₀ (pwins r N f) c n).2.2| ∂ρ =
        ∑ k ∈ range n', ∫ f, |(pchain r A s₀ (pwins r N f) c n).2.2| ∂ρ := by
          rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun k _ => by
          rw [hL k]; exact age_step hcρ hα r A s₀ h0 c hn _
  rw [sum_add_distrib, sum_add_distrib] at hstep
  have hT0 : ∑ k ∈ range n', gap ρ (cutT r N ((k : ℝ≥0) * r) 0) (s₀.2.1 - s₀.1) ≤
      n' * (K * (1 + d0 / r)) := by
    have h := hb 0 (mem_range.2 (Nat.succ_pos n)) (s₀.2.1 - s₀.1)
    rw [div_le_iff₀ hpos] at h
    simp only [Int.cast_zero, sub_zero] at h
    rw [← hd0def, abs_of_nonneg hd0] at h
    simp only [cutT_age]
    calc _ ≤ _ := h
      _ = _ := by ring
  have hB0 : ∑ k ∈ range n', ∑ j ∈ range (n + 1), ∫ G, (evSet r A s₀ c n j).indicator 1 G *
      gap ρ (cutT r N ((k : ℝ≥0) * r) j)
        ((pchain r A s₀ (gwin r j G) c j).2.1 - (pchain r A s₀ (gwin r j G) c j).1) ∂ρ ≤
      n' * (K * (1 + d0 / r)) := by
    rw [sum_comm]
    calc _ ≤ ∑ j ∈ range (n + 1), n' * K * ∫ G, (evSet r A s₀ c n j).indicator (1 : Film → ℝ) G *
          wt r (pchain r A s₀ (gwin r j G) c j) ∂ρ :=
          sum_le_sum fun j hj => bot_avg hcρ hα h1 A s₀ c hn
            (Nat.lt_succ_iff.mp (mem_range.mp hj)) hpos (hb j hj)
      _ = n' * K * (1 + d0 / r) := by rw [← mul_sum, ev_sum hcρ h1 A s₀ hab c hn]
      _ = _ := by ring
  have hE0 := exc_tele r hn n' (fun t => ∫ f, prof t 0 f ∂ρ)
  rw [hE0] at hstep
  have hfin : n' * ∫ f, |(pchain r A s₀ (pwins r N f) c n).2.2| ∂ρ ≤
      n' * (2 * K * (1 + d0 / r) +
        ∑ i ∈ range n, 2 * ((∫ f, prof (age (tau r N i) r n') 0 f ∂ρ -
          ∫ f, prof (tau r N i) 0 f ∂ρ) / n' - ∫ f, prof r 0 f ∂ρ)) := by
    have e : n' * (2 * K * (1 + d0 / r) +
        ∑ i ∈ range n, 2 * ((∫ f, prof (age (tau r N i) r n') 0 f ∂ρ -
          ∫ f, prof (tau r N i) 0 f ∂ρ) / n' - ∫ f, prof r 0 f ∂ρ)) =
        n' * (K * (1 + d0 / r)) + n' * (K * (1 + d0 / r)) +
        ∑ i ∈ range n, 2 * (∫ f, prof (age (tau r N i) r n') 0 f ∂ρ -
          ∫ f, prof (tau r N i) 0 f ∂ρ - n' * ∫ f, prof r 0 f ∂ρ) := by
      rw [mul_add, mul_sum]
      have e2 : ∀ i ∈ range n, (n':ℝ) * (2 * ((∫ f, prof (age (tau r N i) r n') 0 f ∂ρ -
          ∫ f, prof (tau r N i) 0 f ∂ρ) / n' - ∫ f, prof r 0 f ∂ρ)) =
          2 * (∫ f, prof (age (tau r N i) r n') 0 f ∂ρ -
            ∫ f, prof (tau r N i) 0 f ∂ρ - n' * ∫ f, prof r 0 f ∂ρ) := fun i _ => by
        field_simp
      rw [sum_congr rfl e2]
      ring
    rw [e]
    linarith
  exact le_of_mul_le_mul_left hfin hpos

/-- **E:power-edge-rewards** (book Chapter 14): uniformly in n and in all r large, E|y_n| ≤ C(1 +
x_0 + n δ_r/M_r), with y = β D/M_r, x_0 = (b_0 − a_0)/r and δ_r = r v − E f_r(0). The windows
are the N windows of duration r of one film, newest first, and the coin word c is fixed
(`edge_rewards_avg` for the fair coin). -/
theorem edge_rewards (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ))
    (hedge : ∀ u, velocity ρ frames (marks ∘ flags) u =
      velocity ρ frames (marks ∘ flags) 0 + α * |u|) :
    ∃ C r₀ : ℝ, 0 < C ∧ ∀ r : Time, r₀ ≤ r → ∀ T : ℝ, (r:ℝ) ≤ T →
      ∀ A β : ℝ, 0 ≤ β → ∀ a₀ b₀ : ℤ, a₀ ≤ b₀ → ∀ N n : ℕ, n ≤ N → ∀ c : ℕ → Bool,
        ∫ f, |ys β (Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r)
            (pchain r A (a₀, b₀, 0) (pwins r N f) c n)| ∂ρ ≤
          β * (C * (1 + ((b₀ - a₀ : ℤ) : ℝ) / r) +
            2 * n * ((r:ℝ) * velocity ρ frames (marks ∘ flags) 0 - ∫ f, prof r 0 f ∂ρ) /
              Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r) := by
  obtain ⟨C, r₀, hC, hage⟩ := age_film hcρ hα hedge
  refine ⟨2 * C, max r₀ 1, by positivity, fun r hr T hT A β hβ a₀ b₀ hab N n hn c => ?_⟩
  have hr0 : r₀ ≤ r := (le_max_left _ _).trans hr
  have h1 : (1:ℝ) ≤ r := (le_max_right _ _).trans hr
  have hM : 0 < Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r :=
    Mr_pos (by linarith)
  have hcore := rewards_le hcρ hα hage hr0 h1 hT A (a₀, b₀, 0) rfl hab c hn
  dsimp only at hcore
  have e : (fun f => |ys β (Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r)
      (pchain r A (a₀, b₀, 0) (pwins r N f) c n)|) = fun f =>
      β / Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r *
        |(pchain r A (a₀, b₀, 0) (pwins r N f) c n).2.2| := by
    funext f
    simp only [ys]
    rw [abs_div, abs_mul, abs_of_nonneg hβ, abs_of_pos hM]
    ring
  rw [e, integral_const_mul]
  calc _ ≤ β / Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r *
        (2 * (C * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r) *
          (1 + ((b₀ - a₀ : ℤ) : ℝ) / r) +
        2 * n * ((r:ℝ) * velocity ρ frames (marks ∘ flags) 0 - ∫ f, prof r 0 f ∂ρ)) :=
        mul_le_mul_of_nonneg_left hcore (div_nonneg hβ hM.le)
    _ = _ := by field_simp

lemma coinAvg_le (K : ℕ) {X : (ℕ → Bool) → ℝ} {B : ℝ} (h : ∀ c, X c ≤ B) : coinAvg K X ≤ B := by
  unfold coinAvg
  rw [div_le_iff₀ (by positivity)]
  have hs := sum_le_sum (s := (univ : Finset (Fin K → Bool))) fun w _ => h (cext w)
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul] at hs
  push_cast at hs
  linarith

/-- E:power-edge-rewards with the fair coin over the first K steps (`coinAvg`). -/
theorem edge_rewards_avg (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ))
    (hedge : ∀ u, velocity ρ frames (marks ∘ flags) u =
      velocity ρ frames (marks ∘ flags) 0 + α * |u|) :
    ∃ C r₀ : ℝ, 0 < C ∧ ∀ r : Time, r₀ ≤ r → ∀ T : ℝ, (r:ℝ) ≤ T →
      ∀ A β : ℝ, 0 ≤ β → ∀ a₀ b₀ : ℤ, a₀ ≤ b₀ → ∀ N n : ℕ, n ≤ N → ∀ K : ℕ,
        coinAvg K (fun c => ∫ f, |ys β (Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r)
            (pchain r A (a₀, b₀, 0) (pwins r N f) c n)| ∂ρ) ≤
          β * (C * (1 + ((b₀ - a₀ : ℤ) : ℝ) / r) +
            2 * n * ((r:ℝ) * velocity ρ frames (marks ∘ flags) 0 - ∫ f, prof r 0 f ∂ρ) /
              Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r) := by
  obtain ⟨C, r₀, hC, h⟩ := edge_rewards hcρ hα hedge
  exact ⟨C, r₀, hC, fun r hr T hT A β hβ a₀ b₀ hab N n hn K =>
    coinAvg_le K fun c => h r hr T hT A β hβ a₀ b₀ hab N n hn c⟩

end Rewards

end TetrominoDeposition.Cell.Edge
