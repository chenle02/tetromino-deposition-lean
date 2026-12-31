/-
Le Chen. A window has enough letters: the proof of ManyLetters, by one exponential moment.
-/
module

public import TetrominoDeposition.Mix.LettersTarget
public import TetrominoDeposition.Mix.QuietClosure
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Mix

open Graphical Cell Competition

variable {L : ℕ} [NeZero L] {α : unitInterval}

omit [NeZero L] in
lemma word_nonneg (h : Time) (V : List (Label L)) : 0 ≤ wordMass α h V := by
  have h₁ : 0 ≤ (V.map fun z => markWeight α z.2).prod := by
    refine List.prod_nonneg fun x hx => ?_
    obtain ⟨z,_,rfl⟩ := List.mem_map.1 hx
    exact mark_nonneg _
  have h₂ := NNReal.coe_nonneg h
  unfold wordMass
  positivity

/-- The moment of e^(-1) to the number of letters. -/
lemma letters_moment (h : Time) :
    HasSum (fun V : List (Label L) => wordMass α h V*Real.exp (-1)^V.length)
      (Real.exp (-((L:ℝ)*h)*(1-Real.exp (-1)))) := by
  have key := (list_exp (f:=fun z : Label L => markWeight α z.2*Real.exp (-1))
    (fun z => mul_nonneg (mark_nonneg _) (Real.exp_pos _).le) (NNReal.coe_nonneg h)).mul_left
      (Real.exp (-((L:ℝ)*h)))
  rw [← Finset.sum_mul,mark_total,← Real.exp_add] at key
  convert key using 1
  · funext V
    rw [List.prod_map_mul,List.map_const',List.prod_replicate]
    unfold wordMass
    ring
  · congr 1
    ring

universe v

/-- **Enough letters**, with c = 1/8. -/
theorem manyLetters : ManyLetters.{v} := by
  classical
  refine ⟨1/8,by norm_num,?_⟩
  intro α Ω _ P _ N B g d L _ s t hst
  have hts : ((t-s : Time):ℝ) = (t:ℝ)-s := NNReal.coe_sub hst
  rw [← hts]
  set h : Time := t-s with hh
  have hw := window_sum (a:=d) (H:=L) g hst fun V => ((V.length:ℕ):ℝ) < L*(h:ℝ)/2
  refine hw.trans_le ?_
  have hs := (letters_moment (L:=L) (α:=α) h).mul_left (Real.exp (L*(h:ℝ)/2))
  have hcmp (V : List (Label L)) : (if ((V.length:ℕ):ℝ) < L*(h:ℝ)/2 then wordMass α h V else 0) ≤
      Real.exp (L*(h:ℝ)/2)*(wordMass α h V*Real.exp (-1)^V.length) := by
    have hn := word_nonneg (α:=α) h V
    split_ifs with hV
    · have : 1 ≤ Real.exp (L*(h:ℝ)/2)*Real.exp (-1)^V.length := by
        rw [← Real.exp_natCast_mul,← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      calc wordMass α h V = wordMass α h V*1 := (mul_one _).symm
        _ ≤ wordMass α h V*(Real.exp (L*(h:ℝ)/2)*Real.exp (-1)^V.length) := by gcongr
        _ = _ := by ring
    · positivity
  refine (Summable.tsum_le_tsum hcmp (hs.summable.of_nonneg_of_le (fun V => ?_) hcmp)
    hs.summable).trans ?_
  · split_ifs
    exacts [word_nonneg h V,le_rfl]
  rw [hs.tsum_eq,← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have he : Real.exp (-1) ≤ 3/8 := by
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hp : 0 ≤ (L:ℝ)*h := mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left he hp]

end TetrominoDeposition.Mix
