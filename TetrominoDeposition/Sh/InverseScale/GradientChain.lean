/-
Le Chen. T:sh-order. The path rule applied to successive slabs, backwards in time. Each
new output is fixed by the later slabs, so exponential moments multiply (Chapter 20).
-/
module

public import TetrominoDeposition.Sh.InverseScale.RuleTails
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.InverseScale

open Graphical Cell

universe u

attribute [local instance] wordSpace

local instance wordDiscrete : DiscreteMeasurableSpace (List ℤ) := ⟨fun _ => trivial⟩

/-- The words of a rule f on j slabs of length s, from the output y at time js back to zero. -/
def chain (f : Counts → List ℤ) (s : Time) (n : Counts) : ℕ → ℤ → List ℤ
  | 0, _ => []
  | j + 1, y => f (anchorSlab n (j * s) s y) ++
      chain f s n j (y + (f (anchorSlab n (j * s) s y)).sum)

/-- The counts up to time a. -/
def past (a : Time) (n : Counts) : Counts := fun i r => n i (min r a)

variable {f : Counts → List ℤ} {s : Time} {n : Counts}

lemma past_meas (a : Time) : Measurable (past a) := by unfold past; fun_prop

lemma slab_meas (a t : Time) (y : ℤ) : Measurable fun n => anchorSlab n a t y := by
  unfold anchorSlab; fun_prop

lemma slab_past {a t e : Time} (h : a + t ≤ e) (y : ℤ) :
    anchorSlab (past e n) a t y = anchorSlab n a t y := by
  funext i r
  have h₁ : a + min r t ≤ e := (add_le_add le_rfl (min_le_right _ _)).trans h
  have h₂ : a ≤ e := le_self_add.trans h
  simp only [anchorSlab, past, min_eq_left h₁, min_eq_left h₂]

lemma slab_elapsed (n : Counts) (a t : Time) (y : ℤ) :
    anchorSlab n a t y = anchorSlab (elapsed a n) 0 t y := by
  funext i r
  simp [anchorSlab, elapsed]

/-- The first j slabs read only the counts up to time js. -/
lemma chain_past {e : Time} : ∀ (j : ℕ) (y : ℤ), (j : Time) * s ≤ e →
    chain f s (past e n) j y = chain f s n j y := by
  intro j
  induction j with
  | zero => intro y _; rfl
  | succ j ih =>
    intro y h
    have h' : (j : Time) * s + s ≤ e := by
      rwa [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at h
    simp only [chain, slab_past h', ih _ (le_self_add.trans h')]

lemma chain_meas (hf : Measurable f) (s : Time) :
    ∀ (j : ℕ) (y : ℤ), Measurable fun n => chain f s n j y := by
  intro j
  induction j with
  | zero => intro y; exact measurable_const
  | succ j ih =>
    intro y
    have h₁ : Measurable fun p : List ℤ × Counts => p.1 ++ chain f s p.2 j (y + p.1.sum) :=
      measurable_from_prod_countable_right fun w =>
        (measurable_from_top (f := fun c : List ℤ => w ++ c)).comp (ih (y + w.sum))
    exact h₁.comp ((hf.comp (slab_meas _ s y)).prodMk measurable_id)

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

/-- The past and the future of a fixed time. -/
lemma past_indep (h : Clocks P N) (a : Time) :
    IndepFun (fun ω => past a (N ω)) (fun ω => elapsed a (N ω)) P ∧
      IdentDistrib (fun ω => elapsed a (N ω)) N P P := by
  obtain ⟨hi, hd⟩ := cut_inputs (square_inputs h) a
  exact ⟨hi.comp measurable_fst measurable_fst, hd.comp measurable_fst⟩

/-- A multiplicative function of the chain has at most the product of the single means. -/
theorem chain_moment (h : Clocks P N) (hf : Measurable f) (s : Time) {ψ : List ℤ → ℝ≥0∞}
    (h0 : ψ [] ≤ 1) (hψ : ∀ v w, ψ (v ++ w) = ψ v * ψ w) {ρ : ℝ≥0∞}
    (hρ : ∀ y, ∫⁻ ω, ψ (f (anchorSlab (N ω) 0 s y)) ∂P ≤ ρ) :
    ∀ (j : ℕ) (y : ℤ), ∫⁻ ω, ψ (chain f s (N ω) j y) ∂P ≤ ρ ^ j := by
  have mψ : Measurable ψ := measurable_from_top
  intro j
  induction j with
  | zero =>
    intro y
    simpa [chain] using h0
  | succ j ih =>
    intro y
    set a := (j : Time) * s
    let F := fun v : Counts => f (anchorSlab v 0 s y)
    let G := fun p : Counts × Counts => ψ (F p.2) * ψ (chain f s p.1 j (y + (F p.2).sum))
    have mF : Measurable F := hf.comp (slab_meas 0 s y)
    have mG : Measurable G := by
      refine (mψ.comp (mF.comp measurable_snd)).mul (mψ.comp ?_)
      have h₁ : Measurable fun p : List ℤ × Counts => chain f s p.2 j (y + p.1.sum) :=
        measurable_from_prod_countable_right fun w => chain_meas hf s j (y + w.sum)
      exact h₁.comp ((mF.comp measurable_snd).prodMk measurable_fst)
    obtain ⟨hi, hd⟩ := past_indep h a
    have m₁ : Measurable fun ω => past a (N ω) := (past_meas a).comp h.1
    have m₂ : Measurable fun ω => elapsed a (N ω) := (elapsed_meas a).comp h.1
    have e (ω : Ω) : ψ (chain f s (N ω) (j + 1) y) = G (past a (N ω), elapsed a (N ω)) := by
      simp only [chain, hψ, G, F, ← slab_elapsed, chain_past j _ (le_refl a)]
      rfl
    have : IsProbabilityMeasure (P.map fun ω => past a (N ω)) :=
      (Measure.isProbabilityMeasure_map_iff m₁.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (P.map fun ω => elapsed a (N ω)) :=
      (Measure.isProbabilityMeasure_map_iff m₂.aemeasurable).mpr inferInstance
    calc ∫⁻ ω, ψ (chain f s (N ω) (j + 1) y) ∂P
        = ∫⁻ ω, G (past a (N ω), elapsed a (N ω)) ∂P := lintegral_congr e
      _ = ∫⁻ p, G p ∂((P.map fun ω => past a (N ω)).prod (P.map fun ω => elapsed a (N ω))) := by
          rw [← hi.map_prod_eq_prod_map_map m₁.aemeasurable m₂.aemeasurable,
            lintegral_map mG (m₁.prodMk m₂)]
      _ = ∫⁻ v, ∫⁻ u, G (u, v) ∂(P.map fun ω => past a (N ω))
            ∂(P.map fun ω => elapsed a (N ω)) := lintegral_prod_symm' _ mG
      _ ≤ ∫⁻ v, ψ (F v) * ρ ^ j ∂(P.map fun ω => elapsed a (N ω)) := by
          refine lintegral_mono fun v => ?_
          have mc : Measurable fun u => ψ (chain f s u j (y + (F v).sum)) :=
            mψ.comp (chain_meas hf s j _)
          simp only [G]
          rw [lintegral_const_mul _ mc, lintegral_map mc m₁]
          refine mul_le_mul' le_rfl ?_
          simp only [chain_past j _ (le_refl a)]
          exact ih _
      _ = (∫⁻ v, ψ (F v) ∂(P.map fun ω => elapsed a (N ω))) * ρ ^ j :=
          lintegral_mul_const _ (mψ.comp mF)
      _ ≤ ρ * ρ ^ j := by
          refine mul_le_mul' ?_ le_rfl
          rw [hd.map_eq]
          exact (lintegral_map (f := fun v => ψ (F v)) (mψ.comp mF) h.1).trans_le (hρ y)
      _ = ρ ^ (j + 1) := (pow_succ' _ _).symm

/-- The chain of the path rule is a path. -/
lemma chain_moves (h : Clocks P N) {A : ℝ} (hA : 0 ≤ A) (s : Time) (dir : Bool) :
    ∀ᵐ ω ∂P, ∀ (j : ℕ) (y : ℤ), ∃ q, Route (N ω) (marks full) 0 y (Ioc 0 (j * s))
      (chain (pick A s dir) s (N ω) j y) (y + (chain (pick A s dir) s (N ω) j y).sum) q := by
  have ha : ∀ᵐ ω ∂P, ∀ (j : ℕ) (y : ℤ), let w := pick A s dir (anchorSlab (N ω) (j * s) s y)
      moves 1 (N ω) full (j * s) y (Ioc (j * s) (j * s + s)) w (y + w.sum) (reward 1 w) := by
    rw [ae_all_iff]
    intro j
    rw [ae_all_iff]
    exact fun y => word_moves h hA _ s y dir
  filter_upwards [ha] with ω hω j
  induction j with
  | zero =>
    intro y
    refine ⟨0, ?_⟩
    simp only [chain, List.sum_nil, add_zero]
    refine .stop fun v hv => ?_
    simp at hv
  | succ j ih =>
    intro y
    obtain ⟨⟨d, hd⟩, -⟩ := hω j y
    obtain ⟨q, hq⟩ := ih (y + (pick A s dir (anchorSlab (N ω) (j * s) s y)).sum)
    have hj := join_route (show (0 : Time) ≤ j * s from bot_le) le_self_add hd hq
    refine ⟨q + d, ?_⟩
    have e : ((j + 1 : ℕ) : Time) * s = j * s + s := by push_cast; ring
    rw [e]
    simpa only [chain, List.sum_append, add_assoc] using hj

end TetrominoDeposition.Sh.InverseScale
