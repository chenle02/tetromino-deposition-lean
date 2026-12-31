/-
Le Chen. The late upper bound from the block replacement. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.LateUpper.Block
public import TetrominoDeposition.Ring.LateUpper.Target
public import TetrominoDeposition.Ring.ConditionalArray.Closure
public import TetrominoDeposition.Ring.BlockReplace.Closure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ring

open Graphical Lift BlockReplace LateUpper

attribute [local instance] Lift.wordSpace Lift.wordSingleton

/-- 5J from 5I. K = 12 K₄, with K₄ from at q = 4. The cuts are t + min(jT, s) for j ≤ ⌈s/T⌉; 5D
gives the product law and the exchanges, 5C sums the martingale differences, and 5I bounds
each by 4 K₄ B(T). -/
theorem lateUpper_of.{u} (hBR : BlockReplace.{0}) : LateUpper.{u} := by
  intro α hα
  refine ⟨(freshIntervals.{u} α).1, ?_⟩
  intro B t₀ a b R F c hB hab hb hR hF hc C p hC hp
  obtain ⟨L₀, K, hL₀, hK, hCA⟩ :=
    ((conditionalArray.{u} α hα).2 B t₀ a b R F c hB hab hb hR hF hc C p hC hp).1 4
      (by norm_num)
  refine ⟨L₀, 12 * K, hL₀, by positivity, ?_⟩
  intro Ω _ P _ N Mk hm v hpen hjoin L _ hL T hT hBT t u htu s hsT H z X X₀
  have hT0 : 0 < T := by linarith [hB.1]
  have hBT0 : 0 < B T := hB.2.2.2.1 T hT
  have hL3 : 3 ≤ L := by omega
  have hs0 : 0 ≤ s := by linarith
  have e4 : ENNReal.ofReal 4 = 4 := ENNReal.ofReal_ofNat 4
  set k := ⌈s / T⌉₊ with hk
  have hk0 : 0 < k := blocks_pos hT0 hsT
  set ct := cut t T s with hct
  have hmono : Monotone ct := cut_mono hT0.le
  have hct0 : ct 0 = t := cut_zero hs0
  have hctk : ct k = u := by
    rw [hct, cut_last hT0]
    apply NNReal.eq
    rw [NNReal.coe_add, Real.coe_toNNReal _ hs0]
    show (t : ℝ) + ((u : ℝ) - t) = u
    ring
  obtain ⟨-, -, hWmp, -, hσ⟩ := (freshIntervals.{u} α).2 Ω P N Mk hm L k
    (fun j : Fin (k + 1) => ct j) (fun _ _ h => hmono h)
  set W : Ω → Fin k → List (Letter L) :=
    fun ω j => Returns.sliceWord L (N ω) (Mk ω) (ct j) (ct (j + 1)) with hWdef
  have hW : MeasurePreserving W P _ := hWmp
  have hQprob : ∀ {Q : Measure (Fin k → List (Letter L))}, MeasurePreserving W P Q →
      IsProbabilityMeasure Q := by
    intro Q h
    rw [← h.map_eq]
    exact (Measure.isProbabilityMeasure_map_iff h.measurable.aemeasurable).mpr inferInstance
  have := hQprob hW
  have hfit : ∀ ω j, Fits (W ω j) := fun ω j => slice_fits hL3 _ _ _ _
  have hflat : ∀ᵐ ω ∂P, (List.ofFn (W ω)).flatten = Returns.sliceWord L (N ω) (Mk ω) t u := by
    have h := prefix_flatten hm L ct hmono k
    rw [hct0, hctk] at h
    exact h
  have hlen : Integrable (fun ω => ((List.ofFn (W ω)).flatten.length : ℝ)) P := by
    refine (length_integrable hm L t u).congr ?_
    filter_upwards [hflat] with ω h
    rw [h]
  set M := K * B T with hM
  let cc : Fin k → ℝ := fun i => v * (((ct (i + 1) : Time) : ℝ) - ct i)
  have hRb : ∀ i : Fin k, MemLp (fun ω => Passages.flatRange (pre i (W ω))) 4 P ∧
      lpNorm (fun ω => Passages.flatRange (pre i (W ω))) 4 P ≤ M := by
    intro i
    have h := (hCA Ω P N Mk hm hpen hjoin L hL T hT hBT t (ct i)
      (by rw [← hct0]; exact hmono (Nat.zero_le _))).2
    rw [e4] at h
    have hpre : ∀ᵐ ω ∂P, Passages.flatRange (pre i (W ω)) =
        Passages.flatRange ((word L (N ω) (Mk ω) (ct i)).drop (total (sites L (N ω)) t)) := by
      have hp := prefix_flatten hm L ct hmono i
      rw [hct0] at hp
      filter_upwards [hp] with ω hω
      rw [pre_eq]
      exact congrArg Passages.flatRange hω
    exact ⟨h.2.1.ae_eq (hpre.mono fun ω h => h.symm), (lpNorm_congr hpre 4) ▸ h.2.2⟩
  have hDb : ∀ i : Fin k, MemLp (fun ω => Passages.cost (W ω i) (cc i)) 4 P ∧
      lpNorm (fun ω => Passages.cost (W ω i) (cc i)) 4 P ≤ M := by
    intro i
    have h := (hCA Ω P N Mk hm hpen hjoin L hL T hT hBT (ct i) (ct (i + 1))
      (hmono (Nat.le_succ _))).1 (cut_gap hT0.le hs0 i)
    rw [e4] at h
    exact ⟨h.2.1, h.2.2⟩
  have hcore := core hBR z hW hσ hk0 hfit hlen
    (fun ω => Returns.sliceWord L (N ω) (Mk ω) t u) hflat cc M hRb hDb
  refine ⟨hcore.1, ?_⟩
  have h2 : lpNorm X₀ 4 P ^ 2 ≤ 64 * k * M^2 := hcore.2
  have hkle : (k : ℝ) ≤ 2 * (s / T) := blocks_le hT0 hsT
  have hRHS : 0 ≤ 12 * K * B T * Real.sqrt (s / T) := by positivity
  rw [← pow_le_pow_iff_left₀ lpNorm_nonneg hRHS two_ne_zero]
  have hsT0 : 0 ≤ s / T := div_nonneg hs0 hT0.le
  calc lpNorm X₀ 4 P ^ 2 ≤ 64 * k * M^2 := h2
    _ ≤ 64 * (2 * (s / T)) * M^2 := by gcongr
    _ = 128 * (s / T) * (K * B T)^2 := by rw [hM]; ring
    _ ≤ 144 * (s / T) * (K * B T)^2 := by gcongr; norm_num
    _ = (12 * K * B T * Real.sqrt (s / T))^2 := by
      rw [show (12 * K * B T * Real.sqrt (s / T))^2 =
        144 * (K * B T)^2 * (Real.sqrt (s / T))^2 by ring, Real.sq_sqrt hsT0]
      ring

/-- 5J LateUpper, closed with the 5I proof. -/
theorem lateUpper.{u} : LateUpper.{u} := lateUpper_of blockReplace.{0}

end TetrominoDeposition.Ring
