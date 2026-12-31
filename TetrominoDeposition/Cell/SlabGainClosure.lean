/-
Le Chen. The changed slab raises the best score from i by almost the gain b ℓ, and no best
score by more than 4 b ℓ. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.SlabRise
public import TetrominoDeposition.Cell.SlabOutside
public import TetrominoDeposition.Cell.SlabAlong

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Cell

open Graphical SpatialTest IncrementSupply Traced Return DisjCert Slab

namespace Slab

variable {n : Counts} {B : Bits} {s₁ : Time} {ℓ k : ℕ} {g : ℝ} {i : ℤ} {x q : ℕ → ℤ}

/-- The reward of the first j slabs. -/
lemma chain_above (hn : good n) (h : Chain n B s₁ ℓ k g i x q) :
    ∀ j ≤ k, ((∑ m ∈ Finset.range j, q m : ℤ) : WithBot ℤ) ≤
      passage n (marks B) (level s₁ ℓ j) s₁ (x j) i := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [h.1, show level s₁ ℓ 0 = s₁ by simp [level], Finset.sum_range_zero, WithBot.coe_zero]
    exact passage_stay hn le_rfl
  | succ j ih =>
    intro hj
    rw [Finset.sum_range_succ]
    exact join_scores hn (level_anti s₁ ℓ j.le_succ) (level_le s₁ ℓ j)
      (h.2.1 j (by omega)).ge (ih (by omega))

/-- The reward of the slabs from j on. -/
lemma chain_below (hn : good n) (h : Chain n B s₁ ℓ k g i x q) :
    ∀ m j, j + m = k → ∑ p ∈ Finset.Ico j k, (q p : ℝ) + rest n (marks B) (level s₁ ℓ k) (x k) ≤
      rest n (marks B) (level s₁ ℓ j) (x j) := by
  intro m
  induction m with
  | zero => intro j hj; rw [add_zero] at hj; subst hj; simp
  | succ m ih =>
    intro j hj
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have h₁ := ih (j+1) (by omega)
    have h₂ := rest_add hn (level_anti s₁ ℓ j.le_succ) (h.2.1 j (by omega)).ge
    linarith

end Slab

/-- The gain, for any redraw of the box. That no new launch is at the time of an
old one is not used. -/
theorem slab_change {C₃ C₅ : ℝ} (hC₅ : 1 ≤ C₅) :
    ∀ L C₄ : ℝ, 10^4 ≤ L → 6*C₅ ≤ C₄ →
    ∀ (n n' : Counts) (B B' : Bits), good n → good n' →
    ∀ (h b v : ℝ) (w ℓ k j : ℕ), 1 ≤ h → 0 < b → b ≤ 1/2 → 0 ≤ v → 1 ≤ ℓ → j < k →
      (w:ℝ) + 1 ≤ h → L * h ≤ b * ℓ → b * ℓ ≤ 2 * L * h →
    let R : Time := ((k * ℓ : ℕ) : Time) + (3 * h + 5).toNNReal
    ∀ s s₁ : Time, R ≤ s → s₁ ≤ s → (s:ℝ) ≤ s₁ + (3 * h + 5) →
    ∀ (i : ℤ) (x q : ℕ → ℤ) (W : Set ClockField),
      let a := level s₁ ℓ (j+1)
      Smooth n B s R i (C₄ * R) h C₅ → Chain n B s₁ ℓ k h i x q →
      ConnectedSlab n B v a ℓ (x j) (w+1) (b / (10^5 * (1+v))) C₃ →
      |(x (j+1) : ℝ) - x j| ≤ b / 10^5 * ℓ → (q j : ℝ) ≤ (v + b / 10^5) * ℓ →
      Quiet n a → Quiet n' a → (∃ f : ClockField, fieldOf n' B' =
        BoxRedraw.redraw {z | |z - x j| ≤ (w:ℤ)} a (a + ℓ) (fieldOf n B) f) →
      Wins W v a ℓ (x j) w b → fieldOf n' B' ∈ W →
        rest n (marks B) s₁ i + 0.999 * b * ℓ ≤ rest n' (marks B') s₁ i ∧
        ∀ z : ℤ, rest n' (marks B') s₁ z ≤ rest n (marks B) s₁ z + 4 * b * ℓ ∧
          (6*C₅ * R < |(z:ℝ) - i| → rest n' (marks B') s₁ z = rest n (marks B) s₁ z) := by
  intro L C₄ hL hC₄ n n' B B' hn hn' h b v w ℓ k j hh hb hb1 hv hℓ hjk hw hLb hLb' R s s₁ hRs hs₁
    hs i x q W a hS hch hcon hx hq hqa hqa' hchg hwin hW
  have hRr : (R:ℝ) = k*ℓ + (3*h+5) := by
    simp only [R, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_mul,
      Real.coe_toNNReal _ (show 0 ≤ 3*h+5 by linarith)]
  have hks : ((k*ℓ : ℕ) : Time) ≤ s₁ := by
    rw [← NNReal.coe_le_coe] at hRs ⊢
    rw [hRr] at hRs
    push_cast
    linarith
  have hsR : s - R ≤ level s₁ ℓ k := by
    rw [tsub_le_iff_right]
    have e : level s₁ ℓ k + ((k*ℓ : ℕ) : Time) = s₁ := tsub_add_cancel_of_le hks
    have : level s₁ ℓ k + R = s₁ + (3*h+5).toNNReal := by
      simp only [R]; rw [← add_assoc, e]
    rw [this, ← NNReal.coe_le_coe, NNReal.coe_add,
      Real.coe_toNNReal _ (show 0 ≤ 3*h+5 by linarith)]
    exact hs
  have htop : a + (ℓ:Time) = level s₁ ℓ j := by
    simp only [a]
    rw [← level_succ]
    refine tsub_add_cancel_of_le (le_tsub_of_add_le_left (le_trans ?_ hks))
    rw [← Nat.cast_add]
    exact_mod_cast (show j*ℓ + ℓ ≤ k*ℓ by nlinarith)
  have hRa : s - R ≤ a := hsR.trans (level_anti s₁ ℓ hjk)
  have hatop : a + (ℓ:Time) ≤ s₁ := htop.trans_le (level_le s₁ ℓ j)
  have ha₁ : a ≤ s₁ := level_le s₁ ℓ (j+1)
  have hC : 0 ≤ C₅ := by linarith
  have hℓ0 : (0:ℝ) ≤ ℓ := ℓ.cast_nonneg
  have hkℓ : (0:ℝ) ≤ k*ℓ := by positivity
  -- the site of the slab
  have hs₁a : (s₁:ℝ) - a ≤ k*ℓ := by
    have g₁ : s₁ ≤ a + (((j+1)*ℓ : ℕ) : Time) := le_tsub_add
    have g₁ : (s₁:ℝ) ≤ a + (((j+1)*ℓ : ℕ) : ℝ) := by exact_mod_cast g₁
    have g₂ : (((j+1)*ℓ : ℕ) : ℝ) ≤ ((k*ℓ : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right ℓ hjk
    push_cast at g₁ g₂
    linarith
  have hρ0 : 0 ≤ C₄*R := by
    have : 0 ≤ C₄ := by linarith
    positivity
  have sites : ∀ m ≤ k, |(x m:ℝ) - i| ≤ C₅*(k*ℓ+h) := by
    intro m hm
    obtain ⟨c,hc⟩ := WithBot.ne_bot_iff_exists.1 (chain_passage hn hch m hm)
    obtain ⟨cs,hcs⟩ := passage_route hn (level_le s₁ ℓ m) hc.symm
    have h₁ := (hS.2 (level s₁ ℓ m) s₁ (hsR.trans (level_anti s₁ ℓ hm)) (level_le s₁ ℓ m) hs₁).2
      (x m) i c cs (.inr (by rw [sub_self, abs_zero]; exact hρ0)) hcs
    have h₂ : |(x m:ℝ) - i| ≤ cs.length := by exact_mod_cast (cell_size hcs).1
    have h₃ : (s₁:ℝ) - level s₁ ℓ m ≤ k*ℓ := by
      have g₁ : s₁ ≤ level s₁ ℓ m + ((m*ℓ : ℕ) : Time) := le_tsub_add
      have g₁ : (s₁:ℝ) ≤ level s₁ ℓ m + ((m*ℓ : ℕ) : ℝ) := by exact_mod_cast g₁
      have g₂ : ((m*ℓ : ℕ) : ℝ) ≤ ((k*ℓ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_right ℓ hm
      push_cast at g₁ g₂
      linarith
    refine h₂.trans (h₁.trans ?_)
    gcongr
  have hD : 6*C₅*R ≤ C₄*R := by gcongr
  have hCR : C₅*(k*ℓ+h) + h ≤ 2*(C₅*R) := by
    have g₁ : C₅*(k*ℓ+h) ≤ C₅*R := by gcongr; rw [hRr]; linarith
    have g₂ : (R:ℝ) ≤ C₅*R := le_mul_of_one_le_left R.coe_nonneg hC₅
    have g₃ : h ≤ R := by rw [hRr]; linarith
    linarith
  have hx₀ : |(x j:ℝ) - i| + w + 1 ≤ C₄*R := by
    have g₁ := sites j hjk.le
    have : 0 ≤ C₅*R := by positivity
    linarith
  -- the change
  let ε := b/(10^5*(1+v))
  have hε : 0 ≤ ε := by positivity
  have hεv : (1+v)*(ε*ℓ) = b*ℓ/10^5 := by simp only [ε]; field_simp
  obtain ⟨f,hf⟩ := hchg
  have hZ : ∀ p r g, (p,r) ∉ Box (x j) w a ℓ →
      (fires n (marks B) p r g ↔ fires n' (marks B') p r g) := fun p r g hp =>
    outside_fires hn.1 hn'.1 le_self_add hf hp g
  obtain ⟨⟨q',hret,hq'⟩,hno,-⟩ := hwin n' B' hn' hqa' hW
  have hsmall : 10^4*h ≤ b*ℓ := by
    have : 10^4*h ≤ L*h := by gcongr
    linarith
  have hloss : (1+v)*(ε*ℓ) + (2*w+1+h) ≤ 0.001*(b*ℓ) := by rw [hεv]; linarith
  have hbℓ : 0 ≤ b*ℓ := by positivity
  refine ⟨?_,fun z => ⟨?_,fun hz => ?_⟩⟩
  · -- the new total from i
    obtain ⟨V,hV,-⟩ := hret
    have r₁ := segment_score hn' le_self_add hV
    obtain ⟨c,hc,hcle⟩ := coe_below (chain_above hn hch j hjk.le)
    have r₂ := Slab.same_score hn hn' (fun p r g k => (hZ p r g k).1) (level_le s₁ ℓ j)
      (fun p r h₁ _ h₂ => absurd (h₂.2.2.trans_eq htop) (not_le.2 h₁)) hc
    rw [← htop] at r₂
    have r₃ := rest_add hn' hatop r₂
    have r₄ := rest_add hn' le_self_add r₁
    have r₅ : rest n (marks B) a (x j) ≤ rest n' (marks B') a (x j) := by
      obtain ⟨y,p,hp,hle⟩ := flat_start (b := marks B) (i := x j) hn (zero_le (a := a))
      rw [← rest_eq hn] at hle
      exact hle.trans (below_rest hn' (Slab.same_score hn hn' (fun p r g k => (hZ p r g k).1) zero_le
        (fun p r _ h₁ h₂ => absurd h₂.2.1 (not_lt.2 h₁)) hp))
    have r₆ := abs_le.1 (hS.1 a hRa (ha₁.trans hs₁) (x j) (x (j+1)) (by linarith [w.cast_nonneg (α := ℝ)]) (by
      have := sites (j+1) hjk
      have : 0 ≤ C₅*R := by positivity
      linarith))
    rw [abs_sub_comm] at hx
    have r₇ := chain_below hn hch (k-(j+1)) (j+1) (by omega)
    have r₈ := hch.2.2
    have e : ∑ m ∈ Finset.range k, (q m:ℝ) =
        ∑ m ∈ Finset.range j, (q m:ℝ) + q j + ∑ m ∈ Finset.Ico (j+1) k, (q m:ℝ) := by
      rw [← Finset.sum_range_succ, Finset.sum_range_add_sum_Ico _ hjk]
    have hc' : ∑ m ∈ Finset.range j, (q m:ℝ) ≤ c := by exact_mod_cast hcle
    rw [e] at r₈
    change _ + rest n (marks B) (level s₁ ℓ k) (x k) ≤ rest n (marks B) a (x (j+1)) at r₇
    have a₁ : (v+b)*ℓ = v*ℓ + b*ℓ := by ring
    have a₂ : (v+b/10^5)*ℓ = v*ℓ + b*ℓ/10^5 := by ring
    have a₃ : b/10^5*ℓ = b*ℓ/10^5 := by ring
    rw [NNReal.coe_natCast, a₁] at hq'
    rw [a₂] at hq
    rw [a₃] at hx
    linarith
  · have r := rise_le (z := z) hn hn' hS hC (by linarith) hRa hatop hs₁ hx₀ hv hε hcon
      (fun p r g k => (hZ p r g k).2) (g := 3*b*ℓ) (by positivity) hno
    rw [NNReal.coe_natCast] at r
    linarith
  · refine far_same hn hn' hS hC (by linarith) hRa hatop hs₁ hx₀ hv hε hcon hZ (lt_of_le_of_lt ?_ hz)
    have g₁ := sites j hjk.le
    have g₂ : C₅*((s₁:ℝ)-a+h) ≤ C₅*(k*ℓ+h) := by gcongr
    have : 0 ≤ C₅*R := by positivity
    linarith

theorem slabGain : SlabGain := by
  intro C₃ C₅ _ hC₅
  refine ⟨10^4,6*C₅,by norm_num,by linarith,?_⟩
  intro L C₄ hL hC₄ n n' B B' hn hn' h b v w ℓ k j hh hb hb1 hv hℓ hjk hw hLb hLb' R s s₁ hRs hs₁
    hs i x q W a hS hch hcon hx hq hqa hqa' hchg hwin hW
  exact slab_change hC₅ L C₄ hL hC₄ n n' B B' hn hn' h b v w ℓ k j hh hb hb1 hv hℓ hjk hw hLb hLb'
    s s₁ hRs hs₁ hs i x q W hS hch hcon hx hq hqa hqa' hchg.1 hwin hW

end TetrominoDeposition.Cell
