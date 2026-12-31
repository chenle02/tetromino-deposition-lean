/-
Le Chen. Uniform range bound by iteration over full terminal blocks. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalArray.Target
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring.Passages

open Graphical

/-- The constant is chosen before either physical scale or the sample space. -/
lemma contract_iterate.{u} {q M H : ℝ} (hq : 1 ≤ q) (hM : 0 < M) (hH : 0 < H) :
    ∃ K : ℝ, 0 < K ∧ ∀ T A : ℝ, 0 < T → 0 < A →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (X : Time → Time → Ω → ℝ),
      let e := ENNReal.ofReal q
      (∀ s t : Time, s ≤ t → (t:ℝ) - s ≤ T →
        MemLp (X s t) e P ∧ lpNorm (X s t) e P ≤ M*A) →
      (∀ s t u : Time, s ≤ t → t ≤ u → (u:ℝ) - t = T → MemLp (X s t) e P →
        MemLp (X s u) e P ∧ lpNorm (X s u) e P ≤
          (1/4 : ℝ) ^ (1/q) * lpNorm (X s t) e P + 2*H*A + M*A) →
      ∀ s t : Time, s ≤ t → MemLp (X s t) e P ∧ lpNorm (X s t) e P ≤ K*A := by
  let c := (1/4 : ℝ) ^ (1/q)
  have hc : 0 ≤ c := Real.rpow_nonneg (by norm_num) _
  have hc' : c < 1 := Real.rpow_lt_one (by norm_num) (by norm_num)
    (one_div_pos.mpr (zero_lt_one.trans_le hq))
  let K := (2*H + M) / (1-c)
  have hK : 0 < K := div_pos (add_pos (mul_pos two_pos hH) hM) (sub_pos.mpr hc')
  have hsum : c*K + 2*H + M = K := by
    have eq : K * (1-c) = 2*H + M := div_mul_cancel₀ _ (sub_pos.mpr hc').ne'
    linarith only [eq]
  have hMK : M ≤ K := by linarith only [hsum, hH, mul_nonneg hc hK.le]
  refine ⟨K,hK,?_⟩
  intro T A hT hA Ω _ P X e hbase hstep s u hsu
  have short (t : Time) (hst : s ≤ t) (ht : (t:ℝ) - s ≤ T) :
      MemLp (X s t) e P ∧ lpNorm (X s t) e P ≤ K*A := by
    obtain ⟨hm,hl⟩ := hbase s t hst ht
    exact ⟨hm,hl.trans (mul_le_mul_of_nonneg_right hMK hA.le)⟩
  have run_blocks (n : ℕ) : ∀ v : Time, s ≤ v → (v:ℝ) - s ≤ (n:ℝ)*T →
      MemLp (X s v) e P ∧ lpNorm (X s v) e P ≤ K*A := by
    induction n with
    | zero =>
      intro v hsv hv
      rw [Nat.cast_zero,zero_mul] at hv
      exact short v hsv (hv.trans hT.le)
    | succ n ih =>
      intro v hsv hv
      by_cases h : (v:ℝ) - s ≤ T
      · exact short v hsv h
      let t : Time := ⟨(v:ℝ) - T, by linarith only [h,s.coe_nonneg]⟩
      have ht : (t:ℝ) = (v:ℝ) - T := rfl
      have hst : s ≤ t := NNReal.coe_le_coe.mp (by linarith only [h,ht])
      have htv : t ≤ v := NNReal.coe_le_coe.mp (by linarith only [ht,hT])
      rw [Nat.cast_succ,add_mul,one_mul] at hv
      obtain ⟨hm,hl⟩ := ih t hst (by linarith only [hv,ht])
      obtain ⟨hm',hl'⟩ := hstep s t v hst htv (by linarith only [ht]) hm
      refine ⟨hm',hl'.trans ?_⟩
      calc
        c * lpNorm (X s t) e P + 2*H*A + M*A ≤ c * (K*A) + 2*H*A + M*A :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left hl hc) le_rfl) le_rfl
        _ = (c*K + 2*H + M)*A := by ring
        _ = K*A := by rw [hsum]
  obtain ⟨n,hn⟩ := exists_nat_gt (((u:ℝ) - s)/T)
  exact run_blocks n u hsu ((div_lt_iff₀ hT).mp hn).le

end TetrominoDeposition.Ring.Passages
