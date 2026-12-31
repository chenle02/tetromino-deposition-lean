/-
Le Chen. L:rc-count-range: the range at every fixed count. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.CountRange.Target
public import TetrominoDeposition.Ring.CountRange.Block
public import TetrominoDeposition.Ring.CountRange.Iterate
public import TetrominoDeposition.Ring.ConditionalArray.Closure
public import TetrominoDeposition.Ring.ConditionalReturn.Interval
public import TetrominoDeposition.Ring.Apart.ExitReader

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Ring.CountRange

open Graphical Passages Lift

attribute [local instance] Lift.wordSpace Lift.wordSingleton

universe u

/-- The clock word read from time zero has the prefix law of the whole word. -/
lemma prefixLaw_zero {L : ℕ} [NeZero L] {α : unitInterval} {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} {M : Ω → Cell.Bits}
    (hm : MarkedClocks α P N M) (r : Time)
    (hpre : PoissonEstimates.prefixLaw.{u} α P (fun ω => word L (N ω) (M ω) r) r) :
    PoissonEstimates.prefixLaw.{u} α P
      (fun ω => (word L (N ω) (M ω) r).drop (total (sites L (N ω)) 0)) r := by
  intro S _ Q _ Z hZ J mJ hi hJ
  have hae : (fun ω => (word L (N ω) (M ω) r).drop (total (sites L (N ω)) 0)) =ᵐ[P]
      fun ω => word L (N ω) (M ω) r := by
    filter_upwards [regular_ae hm.1] with ω hn
    exact Separation.from_zero L hn (M ω) r
  exact (hpre S Q Z hZ J mJ hi hJ).trans
    (IdentDistrib.of_ae_eq (Returns.slice_meas L hm 0 r).aemeasurable hae).symm

/-- An eLpNorm bound of the form produced by `cost_at_count`, as a norm bound. -/
lemma lp_of_eLp {S : Type*} [MeasurableSpace S] {Q : Measure S} {f : S → ℝ}
    {q a : ℝ} (hq : 0 < q) (ha : 0 ≤ a)
    (h : eLpNorm f (ENNReal.ofReal q) Q ≤ 2 * 2 ^ (1/q) * ENNReal.ofReal a) :
    MemLp f (ENNReal.ofReal q) Q ∧ lpNorm f (ENNReal.ofReal q) Q ≤ 2 * 2 ^ (1/q) * a := by
  have he : (2 : ENNReal) * 2 ^ (1/q) * ENNReal.ofReal a =
      ENNReal.ofReal (2 * 2 ^ (1/q) * a) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_rpow_of_pos (by norm_num)]
    norm_num
  rw [he] at h
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.mpr hq).ne').mpr
    (h.trans_lt ENNReal.ofReal_lt_top), ?_⟩
  rw [← toReal_eLpNorm]
  calc (eLpNorm f (ENNReal.ofReal q) Q).toReal
      ≤ (ENNReal.ofReal (2 * 2 ^ (1/q) * a)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    _ = 2 * 2 ^ (1/q) * a := ENNReal.toReal_ofReal (by positivity)

/-- L:rc-count-range. -/
theorem countRange.{v} : CountRange.{v} := by
  intro α hα
  obtain ⟨hex, hca⟩ := conditionalArray.{v} α hα
  refine ⟨hex, ?_⟩
  intro B t₀ a b R F c hB hab hb hRb hF hc C p hC hp q hq
  obtain ⟨hmom, hall⟩ := hca B t₀ a b R F c hB hab hb hRb hF hc C p hC hp
  obtain ⟨L₁, Kc, hL₁, hKc, hcost⟩ := hmom q hq
  obtain ⟨L₂, Ka, hL₂, hKa, hpairs⟩ := hall (1/16) (by norm_num)
  obtain ⟨K, hK, hit⟩ := count_iterate.{v} hq (M := 2 * 2 ^ (1/q) * Kc) (H := Ka)
    (by positivity) hKa
  refine ⟨max L₁ L₂, K, le_max_of_le_left hL₁, hK, ?_⟩
  intro Ω _ P _ N M hm vel hpen hjoin L _ hLL T hT hBT hpre S _ Q _ Z hZ j
  have hL1 : L₁ ≤ L := (le_max_left _ _).trans hLL
  have hL2 : L₂ ≤ L := (le_max_right _ _).trans hLL
  have hL3 : 3 ≤ L := by omega
  have hBpos : 0 < B T := hB.2.2.2.1 T hT
  have hT1 : 1 ≤ T := hB.1.trans hT
  have hLpos : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hL6 : (6:ℝ) ≤ L := by exact_mod_cast (show 6 ≤ L by omega)
  set m := ⌊(L:ℝ) * T⌋₊ with hmdef
  have hLT : (6:ℝ) ≤ L * T := by nlinarith
  have hm_le : (m:ℝ) ≤ L * T := Nat.floor_le (by positivity)
  have hm_gt : (L:ℝ) * T - 1 < m := by
    have := Nat.lt_floor_add_one ((L:ℝ) * T)
    linarith
  have hm0 : 0 < m := by
    have : (0:ℝ) < m := by linarith
    exact_mod_cast this
  -- the clock time of n launches, the clock word from time zero and its centring
  let τ : ℕ → Time := fun n => (n : NNReal) / L
  have hτ : ∀ n : ℕ, ((τ n : Time) : ℝ) = n / L := fun n => by simp [τ]
  let w0 : ℕ → Ω → List (Letter L) := fun n ω =>
    (word L (N ω) (M ω) (τ n)).drop (total (sites L (N ω)) 0)
  let hc : ℕ → ℝ := fun n => vel * (((τ n : Time) : ℝ) - ((0 : Time) : ℝ))
  have hpw : ∀ n : ℕ, PoissonEstimates.prefixLaw.{v} α P (w0 n) ((n : NNReal) / L) :=
    fun n => prefixLaw_zero hm (τ n) (hpre (τ n))
  -- the cost of the clock word for n ≤ m launches
  have hcw : ∀ n : ℕ, n ≤ m →
      eLpNorm (fun ω => cost (w0 n ω) (hc n)) (ENNReal.ofReal q) P ≤
        ENNReal.ofReal (Kc * B T) := by
    intro n hn
    have hs : ((τ n : Time) : ℝ) - ((0 : Time) : ℝ) ≤ T := by
      rw [hτ]
      simp only [NNReal.coe_zero, sub_zero]
      rw [div_le_iff₀ hLpos]
      have : (n:ℝ) ≤ m := by exact_mod_cast hn
      nlinarith
    have H := hcost Ω P N M hm hpen hjoin L hL1 T hT hBT 0 (τ n) bot_le
    obtain ⟨H1, -⟩ := H
    obtain ⟨-, hmem, hl⟩ := H1 hs
    exact (ofReal_lpNorm hmem).symm.trans_le (ENNReal.ofReal_le_ofReal hl)
  -- the clock word fails all pairs at m launches with probability ≤ 1/16
  have hfail : P.real {ω | ¬ allPairs (w0 m ω) (hc m) (Ka * B T)} ≤ 1/16 := by
    have hs1 : T/2 ≤ ((τ m : Time) : ℝ) - ((0 : Time) : ℝ) := by
      rw [hτ]
      simp only [NNReal.coe_zero, sub_zero]
      rw [le_div_iff₀ hLpos]
      nlinarith
    have hs2 : ((τ m : Time) : ℝ) - ((0 : Time) : ℝ) ≤ T := by
      rw [hτ]
      simp only [NNReal.coe_zero, sub_zero]
      rw [div_le_iff₀ hLpos]
      nlinarith
    have H := hpairs Ω P N M hm hpen hjoin L hL2 T hT hBT 0 (τ m) bot_le hs1 hs2
    obtain ⟨mG, -, hG, -⟩ := H
    have hG' : 1 - 1/16 ≤ P.real {ω | allPairs (w0 m ω) (hc m) (Ka * B T)} := hG
    have hcomp : P.real {ω | ¬ allPairs (w0 m ω) (hc m) (Ka * B T)} =
        1 - P.real {ω | allPairs (w0 m ω) (hc m) (Ka * B T)} :=
      probReal_compl_eq_one_sub mG
    linarith
  have hfits := hZ.fits_ae (cell_admissible hL3 α)
  -- the first m+1 counts
  have hbase : ∀ r : ℕ, r ≤ m →
      MemLp (fun ξ => flatRange (pre (Z ξ) r)) (ENNReal.ofReal q) Q ∧
        lpNorm (fun ξ => flatRange (pre (Z ξ) r)) (ENNReal.ofReal q) Q ≤
          (2 * 2 ^ (1/q) * Kc) * B T := by
    intro r hr
    have hcc := cost_at_count hZ r (hpw r) (hc r) hq (hcw r hr)
    have mf : AEStronglyMeasurable (fun ξ => flatRange (pre (Z ξ) r)) Q :=
      (((list_meas flatRange).comp (pre_meas r)).comp hZ.1).aestronglyMeasurable
    have hle : eLpNorm (fun ξ => flatRange (pre (Z ξ) r)) (ENNReal.ofReal q) Q ≤
        eLpNorm (fun ξ => cost (pre (Z ξ) r) (hc r)) (ENNReal.ofReal q) Q := by
      refine eLpNorm_mono_ae mf ?_
      filter_upwards [hfits] with ξ hf
      rw [Real.norm_of_nonneg (flatRange_nonneg _), Real.norm_of_nonneg (cost_nonneg _ _)]
      exact flatRange_le (hf r) _
    have h2 := lp_of_eLp (by linarith) (mul_nonneg hKc.le hBpos.le) (hle.trans hcc)
    exact ⟨h2.1, h2.2.trans (le_of_eq (by ring))⟩
  -- one block of m launches
  have hstep : ∀ i : ℕ, MemLp (fun ξ => flatRange (pre (Z ξ) i)) (ENNReal.ofReal q) Q →
      MemLp (fun ξ => flatRange (pre (Z ξ) (i+m))) (ENNReal.ofReal q) Q ∧
        lpNorm (fun ξ => flatRange (pre (Z ξ) (i+m))) (ENNReal.ofReal q) Q ≤
          (1/4 : ℝ) ^ (1/q) * lpNorm (fun ξ => flatRange (pre (Z ξ) i)) (ENNReal.ofReal q) Q +
            2 * Ka * B T + (2 * 2 ^ (1/q) * Kc) * B T := by
    intro i hx
    have hZi := hZ.later i
    have hcb := cost_at_count hZi m (hpw m) (hc m) hq (hcw m le_rfl)
    have hcb' := lp_of_eLp (f := fun ξ => cost (pre (later i (Z ξ)) m) (hc m)) (by linarith)
      (mul_nonneg hKc.le hBpos.le) hcb
    have hcl : lpNorm (fun ξ => cost (pre (later i (Z ξ)) m) (hc m)) (ENNReal.ofReal q) Q ≤
        2 * 2 ^ (1/q) * (Kc * B T) := hcb'.2
    have hpb := pairs_at_count hZi m (hpw m) (hc m) (Ka * B T) (1/16) hfail
    obtain ⟨hy, hyl⟩ := block_step hL3 hZ hq i m (hc m) (Ka * B T)
      (mul_nonneg hKa.le hBpos.le) (hpb.trans (by norm_num)) hcb'.1 hx
    refine ⟨hy, hyl.trans ?_⟩
    linarith [hcl]
  have key := hit (B T) hBpos m hm0 Q (fun j ξ => flatRange (pre (Z ξ) j)) hbase hstep j
  exact ⟨((list_meas flatRange).comp (pre_meas j)).comp hZ.1, key.1, key.2⟩

end TetrominoDeposition.Ring.CountRange
