/-
Ordered rings for arbitrary finite sets of horizontal displacements.
The time bins are (left,right]. For a given strictly ordered series, all
sufficiently fine meshes separate its times, even at a bin endpoint.
We adapt the ordered path count in M. D. Penrose, Growth and roughness of the interface for
ballistic deposition (2008).
-/
module

public import TetrominoDeposition.Graphical.Refinement
import Mathlib.Topology.Algebra.Order.Floor

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Filter Set
open scoped NNReal Topology

namespace TetrominoDeposition.Graphical

def series (n : Counts) (s : Time) (J C : Finset ℤ) : ℕ → ℤ → Set Time → Prop
  | 0, _, _ => True
  | k+1, x, w => ∃ u ∈ w, ∃ j ∈ J, ring n (x-j) u ∧
      ∃ c ∈ C, series n s J C k (x-j+c) (Ioo s u)

variable {Ω : Type*} {N : Ω → Counts} {ω : Ω} {n : Counts} {x : ℤ}
  {s t u r : Time} {J C : Finset ℤ} {m k : ℕ} {w w' : Set Time}

lemma series_mono (h : series n s J C k x w) (hw : w ⊆ w') :
    series n s J C k x w' := by
  cases k with
  | zero => trivial
  | succ k =>
    obtain ⟨u, hu, h'⟩ := h
    exact ⟨u, hw hu, h'⟩

lemma series_strict (hu : s < u) (h : series n s J C k x (Ioo s u)) :
    ∃ v < u, series n s J C k x (Ioc s v) := by
  cases k with
  | zero => exact ⟨s, hu, trivial⟩
  | succ k =>
    obtain ⟨v, hv, h'⟩ := h
    exact ⟨v, hv.2, v, ⟨hv.1, le_rfl⟩, h'⟩

lemma series_of_ordered (hn : regular (N ω))
    (h : ω ∈ ordered N s r J C k x m) :
    series (N ω) s J C k x (Ioc s (tick s r m)) := by
  induction k generalizing x m with
  | zero => trivial
  | succ k ih =>
    simp only [ordered, mem_iUnion, mem_inter_iff, Finset.mem_range] at h
    obtain ⟨i, hi, j, hj, c, hc, hit, rest⟩ := h
    obtain ⟨v, hv, hv'⟩ := (occupied_iff hn).mp hit
    have hsi : s ≤ tick s r i := le_self_add
    refine ⟨v, ⟨hsi.trans_lt hv.1, hv.2.trans (tick_mono s r hi)⟩, j, hj, hv', c, hc, ?_⟩
    exact series_mono (ih rest) fun _ he => ⟨he.1, he.2.trans_lt hv.1⟩

lemma ordered_of_series (hn : regular (N ω)) (h : series (N ω) s J C k x (Ioc s t)) :
    ∃ δ : Time, 0 < δ ∧ ∀ r : Time, r < δ → ∀ m, t ≤ tick s r m →
      ω ∈ ordered N s r J C k x m := by
  induction k generalizing x t with
  | zero => exact ⟨1, zero_lt_one, fun _ _ _ _ => mem_univ _⟩
  | succ k ih =>
    obtain ⟨u, hu, j, hj, hr, c, hc, htail⟩ := h
    obtain ⟨v, hv, hshort⟩ := series_strict hu.1 htail
    obtain ⟨δ, hd, hδ⟩ := ih hshort
    refine ⟨min δ (u-v), lt_min hd (tsub_pos_iff_lt.mpr hv), fun r hδ' m hm => ?_⟩
    obtain ⟨i, hi, hl, hr'⟩ := locate hu.1 (hu.2.trans hm)
    have hvi : v ≤ tick s r i := by
      rw [tick_succ] at hr'
      have hru : v + r < u :=
        lt_of_lt_of_eq (add_lt_add_right (lt_min_iff.mp hδ').2 v) (add_tsub_cancel_of_le hv.le)
      exact le_of_not_gt fun hgt => (hru.trans_le hr').not_ge (add_le_add hgt.le le_rfl)
    simp only [ordered, mem_iUnion, mem_inter_iff, Finset.mem_range]
    exact ⟨i, hi, j, hj, c, hc, (occupied_iff hn).mpr ⟨u, ⟨hl, hr'⟩, hr⟩,
      hδ r (lt_min_iff.mp hδ').1 i hvi⟩

lemma series_iff_grids (hn : regular (N ω)) (hst : s ≤ t) :
    series (N ω) s J C k x (Ioc s t) ↔
    ∀ᶠ m in atTop, ω ∈ ordered N s (mesh s t m) J C k x m := by
  constructor
  · intro h
    obtain ⟨δ, hd, hδ⟩ := ordered_of_series hn h
    filter_upwards [(mesh_small s t).eventually_lt_const hd,
      eventually_gt_atTop (0 : ℕ)] with m hm hm'
    exact hδ _ hm m (tick_end hst hm').ge
  · intro he
    obtain ⟨m, hm, hm'⟩ := (he.and (eventually_gt_atTop (0 : ℕ))).exists
    have h := series_of_ordered hn hm
    rwa [tick_end hst hm'] at h

theorem series_bound [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (h : Clocks P N) (hst : s ≤ t) (J C : Finset ℤ) (k : ℕ) (x : ℤ) :
    let E := {ω | series (N ω) s J C k x (Ioc s t)}
    NullMeasurableSet E P ∧ P.real E ≤ (J.card * C.card * ((t : ℝ) - s))^k / k.factorial :=
  grid_bound h hst J C k x _ fun _ hn => series_iff_grids hn hst

lemma series_widen {s' : Time} (h : series n s J C k x w)
    (hs : s' ≤ s) (hw : w ⊆ w') : series n s' J C k x w' := by
  induction k generalizing x w w' with
  | zero => trivial
  | succ k ih =>
    obtain ⟨u, hu, j, hj, hr, c, hc, ht⟩ := h
    exact ⟨u, hw hu, j, hj, hr, c, hc, ih ht fun _ h' => ⟨hs.trans_lt h'.1, h'.2⟩⟩

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma bounded_series (h : Clocks P N) (J C : Finset ℤ) (x : ℤ) (t : Time) :
    ∀ᵐ ω ∂P, ∃ k, ¬series (N ω) 0 J C (k+1) x (Ioc 0 t) := by
  rw [ae_iff, ← measureReal_eq_zero_iff]
  refine le_antisymm ?_ measureReal_nonneg
  apply ge_of_tendsto (FloorSemiring.tendsto_pow_div_factorial_atTop
    (J.card * C.card * ((t : ℝ) - ((0 : Time) : ℝ))))
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with l hl
  refine le_trans ?_ (series_bound h (show (0 : Time) ≤ t from bot_le) J C l x).2
  refine measureReal_mono ?_
  intro ω hω
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  exact of_not_not fun hno => hω ⟨k, hno⟩

/-- Countable anchors and integer horizons suffice for every real subinterval. -/
theorem bounded_series_all (h : Clocks P N) (J C : Finset ℤ) :
    ∀ᵐ ω ∂P, ∀ s t : Time, s ≤ t → ∀ x, ∃ k, ¬series (N ω) s J C (k+1) x (Ioc s t) := by
  have hall : ∀ᵐ ω ∂P, ∀ x : ℤ, ∀ m : ℕ, ∃ k, ¬series (N ω) 0 J C (k+1) x (Ioc 0 m) :=
    ae_all_iff.mpr fun x => ae_all_iff.mpr fun m => bounded_series h J C x m
  filter_upwards [hall] with ω hω
  intro s t _ x
  obtain ⟨m, hm⟩ := exists_nat_ge t
  obtain ⟨k, hk⟩ := hω x m
  exact ⟨k, fun he => hk (series_widen he bot_le fun u hu =>
    ⟨lt_of_le_of_lt bot_le hu.1, hu.2.trans hm⟩)⟩

end TetrominoDeposition.Graphical
