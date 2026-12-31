/-
Le Chen. Right-end passage window invariance on good and rational grid measurability.
-/
module

public import TetrominoDeposition.Exchange.PriceTable.TimePassage

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Exchange.PriceTable

open Graphical Cell
open TetrominoDeposition.Cell TetrominoDeposition.Speed.AffineTails

lemma scoreDepth_le_of_time_le_good {n : Counts} (hn : good n) {y : ℤ} {t' s : Time}
    (hts : t' ≤ s) :
    scoreDepth n y (initialWindow t') .output ≤ scoreDepth n y (initialWindow s) .output := by
  have heout (t : Time) (k : ℕ) : seek .output n outputs inputs (0 : Time) t y k ↔
      k ≤ extent (seek .output n outputs inputs (0 : Time) t y) := by
    apply extent_spec
    · trivial
    · intro i hi
      exact series_drop hi
    · obtain ⟨k0, hk0⟩ := hn.2 (0 : Time) t (bot_le : (0 : Time) ≤ t) y
      refine ⟨k0, ?_⟩
      intro hserk
      apply hk0
      apply (chain_series n (0 : Time) (k0 + 1) y (Ioc (0 : Time) t)).mpr
      exact hserk
  have hmem : series n (0 : Time) outputs inputs (scoreDepth n y (initialWindow t') .output) y
      (Ioc (0 : Time) t') :=
    (heout t' _).mpr le_rfl
  have hser : series n (0 : Time) outputs inputs (scoreDepth n y (initialWindow t') .output) y
      (Ioc (0 : Time) s) :=
    series_start_mono hmem (le_refl (0 : Time)) (fun v hv => ⟨hv.1, le_trans hv.2 hts⟩)
  exact (heout s _).mp hser

lemma passage_eq_right_end_good {n : Counts} {b : Marks} {s t1 t2 a : Time} {J : Finset ℤ}
    (hn : good n) (ha : a ≤ t1) (ht12 : t1 ≤ t2) (ht2s : t2 ≤ s)
    (hno : ∀ r ∈ ringTimesSet n s J, ¬ ((t1 : ℝ) < r ∧ r ≤ (t2 : ℝ))) :
    ∀ (x y : ℤ), y ∈ J →
      passage n b a t1 x y = passage n b a t2 x y := by
  intro x y hyJ
  have hfree_all : ∀ (z y : ℤ), y ∈ J → ∀ v : Time, t1 < v → v ≤ t2 → ∀ a₀ : ℤ,
      |a₀ - y| ≤ (4 * (scoreDepth n y (initialWindow t2) .output : ℤ) + 4) → ¬ ring n a₀ v := by
    intro z y hyJ v hv1 hv2 a₀ ha₀ hring
    have hsc : scoreDepth n y (initialWindow t2) .output ≤ scoreDepth n y (initialWindow s) .output :=
      scoreDepth_le_of_time_le_good hn ht2s
    have haA : a₀ ∈ coneAnchors n s J := by
      apply coneAnchors_mem hyJ
      have h4 : (4 : ℤ) * scoreDepth n y (initialWindow t2) .output ≤
          4 * scoreDepth n y (initialWindow s) .output := by omega
      omega
    have hv_mem : (v : ℝ) ∈ ringTimesSet n s J := by
      refine ⟨v, ⟨le_trans hv2 ht2s, a₀, haA, hring⟩, rfl⟩
    have h1 : ((t1 : ℝ)) < (v : ℝ) := by exact_mod_cast hv1
    have h2 : (v : ℝ) ≤ ((t2 : ℝ)) := by exact_mod_cast hv2
    exact hno (v : ℝ) hv_mem ⟨h1, h2⟩
  have hbridge : ∀ (z y : ℤ), y ∈ J → passage n b t1 t2 z y =
      (if z = y then (0 : WithBot ℤ) else ⊥) := by
    intro z y hyJ
    rw [passage_eq_of_ring_free_good hn ht12 le_rfl (hfree_all z y hyJ), passage_instant hn]
  have hg2 : IsGreatest (range fun z => passage n b a t1 x z + passage n b t1 t2 z y)
      (passage n b a t1 x y) := by
    constructor
    · refine ⟨y, ?_⟩
      show passage n b a t1 x y + passage n b t1 t2 y y = passage n b a t1 x y
      rw [hbridge y y hyJ, ite_eq_left rfl, add_zero]
    · rintro v ⟨z, rfl⟩
      dsimp only
      by_cases hzy : z = y
      · subst z
        rw [hbridge y y hyJ, ite_eq_left rfl, add_zero]
      · rw [hbridge z y hyJ, ite_eq_right hzy]
        simp
  have hg1 := cut_max (n := n) (b := b) (s := a) (r := t1) (t := t2) (x := x) (y := y) hn ha ht12
  exact hg2.unique hg1


open MeasureTheory Set Filter
open scoped Topology

lemma measurable_int_of_levels {α : Type*} [MeasurableSpace α] {f : α → ℤ}
    (hf : ∀ k : ℤ, MeasurableSet {a | f a = k}) : Measurable f := by
  intro T hT
  have hpre : f ⁻¹' T = ⋃ k : ℤ, (if k ∈ T then {a | f a = k} else ∅) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · intro haT
      refine ⟨f a, ?_⟩
      simp [haT]
    · rintro ⟨k, hk⟩
      by_cases hkT : k ∈ T
      · simp only [hkT, ite_true] at hk
        exact hk.symm ▸ hkT
      · simp [hkT] at hk
  rw [hpre]
  apply MeasurableSet.iUnion
  intro k
  by_cases hkT : k ∈ T
  · simp [hkT, hf k]
  · simp [hkT]

lemma measurable_prod_int_left {α : Type*} [MeasurableSpace α] {G : ℤ × α → ℝ}
    (hG : ∀ k : ℤ, Measurable (fun x : α => G (k, x))) : Measurable G := by
  intro T hT
  have hpre : G ⁻¹' T = ⋃ k : ℤ, ({k} : Set ℤ) ×ˢ ((fun x : α => G (k, x)) ⁻¹' T) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    constructor
    · intro hp
      exact ⟨p.1, rfl, hp⟩
    · rintro ⟨k, hk1, hk2⟩
      subst hk1
      exact hk2
  rw [hpre]
  apply MeasurableSet.iUnion
  intro k
  exact (measurableSet_singleton k).prod ((hG k) hT)

lemma int_floor_meas {m : ℕ} : Measurable (fun r : ℝ => ⌊r * (2 ^ m : ℝ)⌋) := by
  apply measurable_int_of_levels
  intro k
  have heq : {r : ℝ | ⌊r * (2 ^ m : ℝ)⌋ = k} = Set.Ico ((k : ℝ) / 2 ^ m) (((k : ℝ) + 1) / 2 ^ m) := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    have hmpos : (0 : ℝ) < 2 ^ m := by positivity
    constructor
    · intro hf
      have h1 := Int.floor_le (r * 2 ^ m)
      have h2 := Int.lt_floor_add_one (r * 2 ^ m)
      rw [hf] at h1 h2
      constructor
      · exact (div_le_iff₀ hmpos).mpr (by linarith)
      · exact (lt_div_iff₀ hmpos).mpr (by linarith)
    · rintro ⟨h1, h2⟩
      apply Int.floor_eq_iff.mpr
      constructor
      · have h3 := (div_le_iff₀ hmpos).mp h1
        linarith
      · have h4 := (lt_div_iff₀ hmpos).mp h2
        linarith
  rw [heq]
  exact measurableSet_Ico

end TetrominoDeposition.Exchange.PriceTable
