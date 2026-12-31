/-
Le Chen. T:sh-order, Q2 (E2 of P:sh-equilibrium), part D3. The event that some path joins two
given sets with enough value. It is read from one time step, and shifts keep its probability.
Also the cut of one path at all multiples of T. The argument is that of
`Mix.ZeroExclude.Found`. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.RayExclude.Strips

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.RayExclude

open Graphical Cell Anchor
open Mix.ZeroExclude (moveClocks)

section Event

variable {a t : Time} {R : Set (ℤ × ℤ)} {lev : ℤ → ℤ → ℝ}

/-- Some path from an output y to a site x, with (y,x) in R, has value above lev y x. -/
def found (R : Set (ℤ × ℤ)) (lev : ℤ → ℤ → ℝ) (a t : Time) : Set Counts :=
  ⋃ e : ℤ × ℤ, ⋃ _ : e ∈ R, reach univ a t e.1 e.2 (lev e.1 e.2)

lemma mem_found {n : Counts} (hn : good n) (hat : a ≤ t) :
    n ∈ found R lev a t ↔ ∃ (y x : ℤ) (q : ℝ), (y,x) ∈ R ∧ lev y x < q ∧ Hop n a t y x q := by
  simp only [found, mem_iUnion, mem_reach_all hn hat]
  constructor
  · rintro ⟨⟨y,x⟩,hR,q,hq,hop⟩; exact ⟨y,x,q,hR,hq,hop⟩
  · rintro ⟨y,x,q,hR,hq,hop⟩; exact ⟨(y,x),hR,q,hq,hop⟩

lemma found_meas : MeasurableSet (found R lev a t) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => reach_meas

lemma found_slab {Ω : Type*} {N : Ω → Counts} :
    MeasurableSet[MeasurableSpace.comap (fun ω => slabCounts a t (N ω)) inferInstance]
      (N ⁻¹' found R lev a t) := by
  simp only [found, preimage_iUnion]
  refine MeasurableSet.iUnion fun e => MeasurableSet.iUnion fun _ => ?_
  refine ⟨pairs a t e.1 e.2 (lev e.1 e.2), pairs_meas _ _ _ _ _, ?_⟩
  rw [reach, preimage_preimage]
  simp only [keep_all]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts}

/-- **Shifts keep the probability.** -/
theorem found_prob (h : Clocks P N) (a T : Time) (p : ℤ) :
    P (N ⁻¹' found {e | (e.1 - p,e.2 - p) ∈ R} (fun y x => lev (y - p) (x - p)) a (a + T)) =
      P (N ⁻¹' found R lev 0 T) := by
  have key : P (N ⁻¹' found {e | (e.1 - p,e.2 - p) ∈ R} (fun y x => lev (y - p) (x - p)) a (a+T)) =
      P ((fun ω => moveClocks a p (N ω)) ⁻¹' found R lev 0 T) := by
    refine measure_congr ?_
    filter_upwards [good_ae h] with ω hω
    rw [mem_preimage, mem_preimage]
    have hop (y x : ℤ) (c : ℝ) : (∃ q, c < q ∧ Hop (moveClocks a p (N ω)) 0 T y x q) ↔
        ∃ q, c < q ∧ Hop (N ω) a (a + T) (y + p) (x + p) q := by
      rw [hop_value (move_good hω a p) zero_le, hop_value hω le_self_add,
        value_move hω zero_le, add_zero]
    rw [mem_found hω le_self_add, mem_found (move_good hω a p) zero_le]
    constructor
    · rintro ⟨y,x,q,hR,hq,h'⟩
      obtain ⟨q', hq', h''⟩ := (hop (y - p) (x - p) _).mpr ⟨q, hq, by simpa using h'⟩
      exact ⟨y - p, x - p, q', hR, hq', h''⟩
    · rintro ⟨y,x,q,hR,hq,h'⟩
      obtain ⟨q', hq', h''⟩ := (hop y x _).mp ⟨q, hq, h'⟩
      exact ⟨y + p, x + p, q', by simpa using hR, by simpa using hq', h''⟩
  rw [key]
  exact (move_same h a p).measure_mem_eq found_meas

/-- **The time steps are independent.** -/
theorem slab_indep (h : Clocks P N) {τ : ℕ → Time} (hτ : Monotone τ) :
    iIndepFun (fun j ω => slabCounts (τ j) (τ (j+1)) (N ω)) P :=
  ((anchorRestart 1 (by simp) Ω P N h).2 τ hτ).comp (fun _ => Prod.fst) fun _ => measurable_fst

end Event

section Chain

variable {n : Counts} {σ : ℕ → Time}

/-- One path cut at the ages σ 0, …, σ j. The pieces are counted from the output. -/
lemma chain_cuts (hσ : Monotone σ) (j : ℕ) {S : ℕ → ℤ → Prop} {y x : ℤ} {cs : List ℤ} {q : ℝ}
    (h : Walk n (σ 0) (σ j) y cs x q)
    (site : ∀ i ≤ j, ∀ (l₁ l₂ : List ℤ) (z : ℤ) (q₁ q₂ : ℝ),
      Walk n (σ i) (σ j) y l₁ z q₁ →
      Walk n (σ 0) (σ i) z l₂ x q₂ → cs = l₁ ++ l₂ → S i z) :
    ∃ (p : ℕ → ℤ) (r : Fin j → ℝ), p 0 = y ∧ p j = x ∧ (∀ i ≤ j, S (j - i) (p i)) ∧
      (∀ i : Fin j, Hop n (σ (j - 1 - i)) (σ (j - 1 - i + 1)) (p i) (p (i + 1)) (r i)) ∧
      ∑ i, r i = q := by
  induction j generalizing y cs q with
  | zero =>
    have g₀ := walk_stay n (σ 0) y
    have hy : S 0 y := site 0 le_rfl [] cs y _ _ g₀ h rfl
    obtain ⟨rfl, rfl⟩ := walk_self h
    refine ⟨fun _ => x,Fin.elim0,rfl,rfl,fun i hi => ?_,fun i => i.elim0,by simp⟩
    obtain rfl := Nat.le_zero.mp hi
    exact hy
  | succ j ih =>
    have h0 : σ 0 ≤ σ j := hσ (Nat.zero_le j)
    have h1 : σ j ≤ σ (j+1) := hσ (Nat.le_succ j)
    have g₀ := walk_stay n (σ (j+1)) y
    have hy : S (j+1) y := site (j+1) le_rfl [] cs y _ _ g₀ h rfl
    obtain ⟨l,m,z,q₁,q₂,g₁,g₂,el,rfl⟩ := h.split h0 h1
    obtain ⟨p,r,hp,hpj,hS,hr,sum⟩ := ih g₂ fun i hi l₁ l₂ z' p₁ p₂ f₁ f₂ em =>
      site i (hi.trans (Nat.le_succ j)) (l ++ l₁) l₂ z' (q₁ + p₁) p₂
        (g₁.join f₁ (hσ hi) h1) f₂
        (by rw [el, em, List.append_assoc])
    let p' : ℕ → ℤ := fun i => Nat.casesOn i y p
    refine ⟨p',Fin.cons q₁ r,rfl,hpj,?_,?_,?_⟩
    · intro i hi
      cases i with
      | zero => exact hy
      | succ i =>
        have e : j + 1 - (i + 1) = j - i := by omega
        rw [e]
        exact hS i (by omega)
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · have : Hop n (σ j) (σ (j+1)) y (p 0) q₁ := ⟨l,by rw [hp]; exact g₁⟩
        simpa [p'] using this
      · have e : j + 1 - 1 - (i.succ : ℕ) = j - 1 - i := by rw [Fin.val_succ]; omega
        rw [e, Fin.cons_succ, Fin.val_succ]
        exact hr i
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [sum]

end Chain

end TetrominoDeposition.Sh.RayExclude
