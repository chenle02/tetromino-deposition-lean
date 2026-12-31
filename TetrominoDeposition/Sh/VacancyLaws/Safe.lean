/- Le Chen. X1b. Size and support under both orders of insertion. -/
module

public import TetrominoDeposition.Sh.VacancyLaws.AgeTarget
public import TetrominoDeposition.Sh.Vacancy.History

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

namespace Bound
variable {D : Rows} {F H : Scores} {K r c b : ℝ} {i : ℤ}

def safe (F : Scores) (r c : ℝ) := ∀ i v, F i = ↑(v : ℝ) → |(i : ℝ)| ≤ r ∧ |v| ≤ c

lemma safe.expand (h : safe F r c) {r' c' : ℝ} (hr : r ≤ r') (hc : c ≤ c') :
    safe F r' c' := fun i v hv => ⟨(h i v hv).1.trans hr,(h i v hv).2.trans hc⟩

lemma safe.site (h : safe F r c) (hi : i ∈ live F) : |(i:ℝ)| ≤ r := by
  obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp hi
  exact (h i v hv.symm).1

lemma safe.add (h : safe F r c) (b : ℝ) :
    safe (fun i => F i + ↑b) r (c + |b|) := by
  intro i v hv
  cases e : F i with
  | bot => simp [e] at hv
  | coe x =>
    simp only [e,← WithBot.coe_add,WithBot.coe_eq_coe] at hv
    subst v
    exact ⟨(h _ _ e).1,(abs_add_le _ _).trans (by gcongr; exact (h _ _ e).2)⟩

lemma safe.max (h : safe F r c) (g : safe H r c) : safe (fun i => max (F i) (H i)) r c := by
  intro i v he
  rcases le_total (F i) (H i) with h'|h'
  · exact g _ _ ((max_eq_right h').symm.trans he)
  exact h _ _ ((max_eq_left h').symm.trans he)

lemma safe.launch (h : safe F r c) (j : ℤ) :
    safe (Vacancy.launch j F) (r+1) (c+1) := by
  intro i v he
  have old (hv : F i = ↑v) := h.expand (le_add_of_nonneg_right zero_le_one)
    (le_add_of_nonneg_right zero_le_one) i v hv
  have new (hl : |(i:ℝ)-(j:ℝ)| ≤ 1) (hv : F j + ↑(1:ℝ) = ↑v) :
      |(i:ℝ)| ≤ r + 1 ∧ |v| ≤ c + 1 := by
    obtain ⟨hr,hc⟩ := h.add 1 j v hv
    rw [abs_one] at hc
    exact ⟨by linarith [abs_sub_abs_le_abs_sub (i:ℝ) (j:ℝ)],hc⟩
  unfold Vacancy.launch at he
  split at he
  next e => exact new (by simp [e]) he
  split at he
  next e =>
    rcases le_total (F i) (F j + ↑(1:ℝ)) with hl|hl
    · exact new (by rcases e with rfl|rfl <;> simp) ((max_eq_right hl).symm.trans he)
    exact old ((max_eq_left hl).symm.trans he)
  exact old he

lemma safe_hat (ha : safe D.A r c) (hb : safe D.B r c) (b : ℝ) :
    safe (hat D b) (r+1) (c+|b|) := by
  have hm : safe (combined D b) r (c+|b|) :=
    (ha.expand le_rfl (le_add_of_nonneg_right (abs_nonneg b))).max (hb.add b)
  unfold hat Exchange.PriceSample.shiftArr
  apply safe.max
  · intro i v he
    dsimp only at he
    split at he
    · simp at he
    exact hm.expand (le_add_of_nonneg_right zero_le_one) le_rfl i v he
  intro i v he
  dsimp only at he
  split at he
  · obtain ⟨hi,hv⟩ := hm (i+1) v he
    push_cast at hi
    exact ⟨by rw [abs_le] at hi ⊢; constructor <;> linarith,hv⟩
  simp at he

lemma safe.score (hf : safe F r c) (hfin : (live F).Finite)
    (hh : ∀ i v, H i = ↑(v : ℝ) → |v| ≤ K * (1 + |(i:ℝ)|)) (hk : 1 ≤ K)
    {v : ℝ} (he : value F H = ↑v) : |v| ≤ c + K * (1 + r) := by
  have hf' : (range (fun x => F x + H x)).Finite := Exchange.PriceIdentity.gSup_range_finite H hfin
  have h := (range_nonempty _).isGreatest_csSup hf'
  obtain ⟨i,hi⟩ := h.1
  have eq : F i + H i = ↑v := hi.trans he
  cases eu : F i with
  | bot => simp [eu] at eq
  | coe u =>
    cases ew : H i with
    | bot => simp [ew] at eq
    | coe w =>
      rw [eu,ew,← WithBot.coe_add,WithBot.coe_eq_coe] at eq
      subst v
      exact (abs_add_le _ _).trans (add_le_add (hf _ _ eu).2
        ((hh _ _ ew).trans (mul_le_mul_of_nonneg_left (by gcongr; exact (hf _ _ eu).1)
          (zero_le_one.trans hk))))

end Bound

end TetrominoDeposition.Sh.Vacancy
