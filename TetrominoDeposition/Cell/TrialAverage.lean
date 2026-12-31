/-
Le Chen. A stopped change of Bernoulli retention probabilities. For the fixed-fraction meeting
bound, Chapter 13. Finite trial representation.
-/
module

public import TetrominoDeposition.Cell.TrialBound

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Cell.Retention

variable {δ : ℝ} {x : State} {L : List Rule} {l : List Trial}

variable {F G : List Trial → ℝ}

lemma average_mono (hd : 0 ≤ δ) (hd' : δ ≤ 1) (n : ℕ)
    (h : ∀ l : List Trial, l.length = n → F l ≤ G l) :
    average δ n F ≤ average δ n G := by
  induction n generalizing F G with
  | zero => exact h [] rfl
  | succ n ih =>
    have hb (b : Trial) : average δ n (fun l => F (b::l)) ≤ average δ n (fun l => G (b::l)) :=
      ih fun _ hl => h _ (congrArg Nat.succ hl)
    simp only [average]
    exact div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (hb _) (hb _)) (sub_nonneg.mpr hd'))
        (mul_le_mul_of_nonneg_left (add_le_add (hb _) (hb _)) hd)) (by norm_num)

lemma average_scale (δ : ℝ) (n : ℕ) (c : ℝ) (F : List Trial → ℝ) :
    average δ n (fun l => c * F l) = c * average δ n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih => simp only [average,ih]; ring

lemma average_one (δ : ℝ) (n : ℕ) : average δ n (fun _ => 1) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [average,ih]; ring

def expect (δ : ℝ) (a : Bool) (L : List Rule) (x : State) (F : State → ℝ) : ℝ :=
  average δ L.length (fun l => F (run δ a L x l))

lemma expect_ordinary (δ : ℝ) (e : Rule) (L : List Rule) (x : State) (F : State → ℝ) :
    expect δ false (e::L) x F =
      (expect δ false L (advance δ e x true) F + expect δ false L (advance δ e x false) F) / 2 := by
  simp only [expect,List.length_cons,average,run,Bool.false_and,Bool.or_false]
  ring

lemma expect_accelerated (δ : ℝ) (e : Rule) (L : List Rule) (x : State) (F : State → ℝ) :
    let p := expect δ true L (advance δ e x true) F
    let q := expect δ true L (advance δ e x false) F
    expect δ true (e::L) x F =
      if active e x then ((1+δ)*p+(1-δ)*q)/2 else (p+q)/2 := by
  cases h : active e x <;> simp [expect,average,run,h] <;> ring

end TetrominoDeposition.Cell.Retention
