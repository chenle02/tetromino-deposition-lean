/-
Le Chen. General jars. Support barriers adapted from Cell.SupportBarrier through Cell.CompareWindows.
-/
module

public import TetrominoDeposition.Sh.Speed.MomentTarget
public import TetrominoDeposition.Cell.CompareWindows

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Speed

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {A : Finset ℤ} {F : Profile ℝ → ℝ} {u U θ t : ℝ}

namespace Barrier

lemma anchor_card (A : Finset ℤ) : (anchors A).card ≤ 4 * A.card := by
  refine (Finset.card_biUnion_le).trans ?_
  have he (i : ℤ) : (Finset.Icc (i-3) i).card = 4 := by rw [Int.card_Icc]; omega
  simp [he, mul_comm]

lemma expanded_card (A : Finset ℤ) (p : ℤ × Mark) : (expanded A p).card ≤ A.card + 6 := by
  refine (Finset.card_union_le _ _).trans ?_
  rw [Int.card_Icc]
  omega

lemma gen_le {E : (Profile ℝ → ℝ) → ℝ} {c : ℝ} (μ : Measure Mark) [IsProbabilityMeasure μ]
    (h : ∀ p, E (F ∘ launch u p) - E F ≤ c) :
    generator μ u A E F ≤ (anchors A).card * c := by
  have hs : (∑ p ∈ anchors A ×ˢ (Finset.univ : Finset Mark), μ.real {p.2}) =
      ((anchors A).card : ℝ) := by
    rw [Finset.sum_product]
    simp
  rw [← hs, Finset.sum_mul]
  exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (h p) measureReal_nonneg

/-- A time interval of length at most the reciprocal of this rate
keeps the change from support level n to n+1 bounded. -/
def supportRate : ℝ := 1 + 96 * Real.exp 2

lemma supportRate_pos : 0 < supportRate := by unfold supportRate; positivity

def fence (ε x n s t : ℝ) :=
  ε * n^2 * Real.exp (x + (t-s) * supportRate * n)

variable {ε x y n s t : ℝ}

lemma fence_pos (he : 0 < ε) (hn : 0 < n) (x s t : ℝ) :
    0 < fence ε x n s t := by unfold fence; positivity

lemma fence_deriv (ε x n s t : ℝ) :
    HasDerivAt (fence ε x n s) (supportRate * n * fence ε x n s t) t := by
  have h := ((((hasDerivAt_id' t).sub_const s).mul_const supportRate).mul_const n).const_add x
  have e := h.exp.const_mul (ε * n^2)
  convert e using 1 <;> unfold fence <;> ring

lemma fence_step (he : 0 < ε) (hn : 1 ≤ n) (hy : y ≤ x + 1)
    (ht : (t-s)*supportRate ≤ 1) :
    fence ε y (n+1) s t ≤ 4 * Real.exp 2 * fence ε x n s t := by
  have h₁ : (n+1)^2 ≤ 4 * n^2 := by nlinarith
  have h₂ : y+(t-s)*supportRate*(n+1) ≤ 2 + (x+(t-s)*supportRate*n) := by linarith
  unfold fence
  calc
    _ ≤ ε * (4 * n^2) * Real.exp (2 + (x+(t-s)*supportRate*n)) := by gcongr
    _ = _ := by rw [Real.exp_add]; ring

lemma fence_large (he : 0 < ε) (hn : 1 ≤ n) {C k : ℝ} (hc : 0 ≤ C)
    (hk : k ≤ 6 * n) (h : 6 * C ≤ n * ε) (x : ℝ) (ht : s ≤ t) :
    k * C * Real.exp x ≤ fence ε x n s t := by
  have hh : 0 ≤ (t-s) * supportRate * n :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) supportRate_pos.le) (by linarith)
  have he' : k*C ≤ ε*n^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hk hc, mul_le_mul_of_nonneg_left h
      (show 0 ≤ n by linarith)]
  unfold fence
  gcongr
  linarith

variable {d : (Profile ℝ → ℝ) → ℝ → ℝ} {b : (Profile ℝ → ℝ) → ℝ}
  {s T ε : ℝ} {n : ℕ}

/-- The comparison problem for all finite observations. The level
b measures the size of an observation on the zero profile. -/
structure ReadComparison (μ : Measure Mark) (u : ℝ)
    (d : (Profile ℝ → ℝ) → ℝ → ℝ) (b : (Profile ℝ → ℝ) → ℝ) : Prop where
  stable : ∀ {A F}, LocalRead A F → ∀ p, LocalRead (expanded A p) (F ∘ launch u p)
  initial : ∀ {A F}, LocalRead A F → d F 0 ≤ 0
  step : ∀ {A F}, LocalRead A F → ∀ p, b (F ∘ launch u p) ≤ b F + 1
  upper : ∀ T : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {A F}, LocalRead A F → ∀ t, 0 ≤ t → t ≤ T →
    d F t ≤ A.card * C * Real.exp (b F)
  slope : ∀ {A F}, LocalRead A F → ContinuousOn (d F) (Ici 0) ∧
    ∃ f' : ℝ → ℝ, ∀ t, 0 ≤ t → HasDerivWithinAt (d F) (f' t) (Ici t) t ∧
      f' t ≤ generator μ u A (fun G => d G t) F

def belowFence (d : (Profile ℝ → ℝ) → ℝ → ℝ) (b : (Profile ℝ → ℝ) → ℝ)
    (ε s T : ℝ) (n : ℕ) :=
  ∀ {A F}, LocalRead A F → A.card ≤ 6 * (n+1) → ∀ t ∈ Icc s T,
    d F t ≤ fence ε (b F) ((n:ℝ)+1) s t

lemma fence_strict {k n X : ℝ} (hx : 0 < X) (hn : 0 < n) (hk : k ≤ 24 * n) :
    k * (4 * Real.exp 2 * X) < supportRate * n * X := by
  have h := mul_le_mul_of_nonneg_right hk (show 0 ≤ 4 * Real.exp 2 * X by positivity)
  unfold supportRate
  linarith [mul_pos hn hx]

lemma ReadComparison.contact (h : ReadComparison μ u d b)
    (he : 0 < ε) (hw : (T-s)*supportRate ≤ 1)
    (ih : belowFence d b ε s T (n+1)) (hf : LocalRead A F)
    (hk : A.card ≤ 6 * (n+1)) (ht : t ∈ Ico s T)
    (eq : d F t = fence ε (b F) ((n:ℝ)+1) s t) :
    generator μ u A (fun G => d G t) F <
      supportRate * ((n:ℝ)+1) * fence ε (b F) ((n:ℝ)+1) s t := by
  have hp := fence_pos he (show 0 < (n:ℝ)+1 by positivity) (b F) s t
  have hk' : ((anchors A).card:ℝ) ≤ 24 * ((n:ℝ)+1) := by
    exact_mod_cast (show (anchors A).card ≤ 24 * (n+1) by have := anchor_card A; omega)
  refine lt_of_le_of_lt (gen_le μ ?_) (fence_strict hp (by positivity) hk')
  intro p
  have hh := ih (h.stable hf p) (by have := expanded_card A p; omega) t ⟨ht.1,ht.2.le⟩
  rw [Nat.cast_succ] at hh
  refine (sub_le_self _ (eq.symm ▸ hp.le : 0 ≤ d F t)).trans (hh.trans ?_)
  refine fence_step he (by simp) (h.step hf p) ?_
  exact (mul_le_mul_of_nonneg_right (show t-s ≤ T-s from by gcongr; exact ht.2.le)
    supportRate_pos.le).trans hw

lemma ReadComparison.descend (h : ReadComparison μ u d b)
    (he : 0 < ε) (hs : 0 ≤ s) (hw : (T-s)*supportRate ≤ 1)
    (hi : ∀ {A F}, LocalRead A F → d F s ≤ 0)
    (ih : belowFence d b ε s T (n+1)) : belowFence d b ε s T n := by
  intro A F hf hk
  obtain ⟨hc,f',hd⟩ := h.slope hf
  have h₀ := (hi hf).trans (fence_pos he (show 0 < (n:ℝ)+1 by positivity) (b F) s s).le
  intro t ht
  refine image_le_of_deriv_right_lt_deriv_boundary (f':=f')
    (hc.mono (show Icc s T ⊆ Ici 0 from fun _ hx => hs.trans hx.1))
    (fun x hx => (hd x (hs.trans hx.1)).1) h₀ (fence_deriv _ _ _ _) ?_ ht
  intro x hx eq
  exact lt_of_le_of_lt (hd x (hs.trans hx.1)).2 (h.contact he hw ih hf hk hx eq)

lemma ReadComparison.bound (h : ReadComparison μ u d b)
    (he : 0 < ε) (hs : 0 ≤ s) (hw : (T-s)*supportRate ≤ 1)
    (hi : ∀ {A F}, LocalRead A F → d F s ≤ 0)
    (n : ℕ) : belowFence d b ε s T n := by
  obtain ⟨C,hc,hb⟩ := h.upper T
  obtain ⟨l,hl⟩ := exists_nat_gt (6*C/ε)
  let m := max n l
  intro A₀ F₀ hf₀ hk₀
  refine Nat.decreasingInduction (n:=m) (motive:=fun k _ => belowFence d b ε s T k)
    (fun _ _ => h.descend he hs hw hi) ?_ (le_max_left n l) hf₀ hk₀
  intro A F hf hk t ht
  refine (hb hf t (hs.trans ht.1) ht.2).trans
    (fence_large he (by simp) hc (by exact_mod_cast hk) ?_ _ ht.1)
  have hl' : (l:ℝ) ≤ m := by exact_mod_cast le_max_right n l
  exact ((div_lt_iff₀ he).mp hl).le.trans (mul_le_mul_of_nonneg_right (by linarith) he.le)

lemma ReadComparison.window (h : ReadComparison μ u d b)
    (hs : 0 ≤ s) (hst : s ≤ t) (hw : (t-s)*supportRate ≤ 1)
    (hi : ∀ {A F}, LocalRead A F → d F s ≤ 0)
    (hf : LocalRead A F) : d F t ≤ 0 := by
  let n := (A.card:ℝ)+1
  have hp := fence_pos zero_lt_one (show 0 < n by unfold n; positivity) (b F) s t
  refine le_of_forall_pos_le_add fun ε he => ?_
  have hb := h.bound (div_pos he hp) hs hw hi A.card hf (by omega) t ⟨hst,le_rfl⟩
  refine hb.trans (le_of_eq ?_)
  rw [zero_add]
  change fence (ε / fence 1 (b F) n s t) (b F) n s t = ε
  rw [show ∀ k, fence k (b F) n s t = k * fence 1 (b F) n s t by
    intro k; unfold fence; ring]
  exact div_mul_cancel₀ _ hp.ne'

lemma ReadComparison.nonpos (h : ReadComparison μ u d b)
    (hf : LocalRead A F) (ht : 0 ≤ t) : d F t ≤ 0 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (t * supportRate)
  have hr := supportRate_pos
  suffices ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → t * supportRate ≤ n →
      ∀ {A F}, LocalRead A F → d F t ≤ 0 from this n t ht hn.le hf
  intro m
  induction m with
  | zero =>
    intro x hx hle A F hf
    rw [Nat.cast_zero] at hle
    have he : x = 0 := le_antisymm (nonpos_of_mul_nonpos_left hle hr) hx
    rw [he]
    exact h.initial hf
  | succ m ih =>
    intro x hx hle A F hf
    rw [Nat.cast_succ] at hle
    by_cases he : x * supportRate ≤ m
    · exact ih x hx he hf
    have h₀ : 0 ≤ (m:ℝ)/supportRate := by positivity
    have h₁ := (div_le_iff₀ hr).mpr (le_of_not_ge he)
    have heq := div_mul_cancel₀ (m:ℝ) hr.ne'
    exact h.window h₀ h₁ (by rw [sub_mul,heq]; linarith)
      (fun hg => ih _ h₀ heq.le hg) hf

end Barrier
end TetrominoDeposition.Sh.Speed
