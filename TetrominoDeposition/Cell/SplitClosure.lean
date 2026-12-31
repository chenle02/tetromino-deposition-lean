module

public import TetrominoDeposition.Cell.BlockLaw
public import TetrominoDeposition.Cell.SplitPrefix

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- Joint law for the actual marked site counts, on the given input
space. Only the identification with the cumulative counts is a.s. -/
theorem finiteSplit : FiniteSplit := by
  refine ⟨blockSplit, ?_⟩
  intro α Ω _ P _ N B h i m t ht h₀
  let x (n : Counts) (j : Fin (m+1)) := n i (t j)
  let F (n : Counts) := differences (x n)
  let G (b : Bits) (k : ℕ) := b (i,k)
  have mf : Measurable F := by
    unfold F differences x
    fun_prop
  have mg : Measurable G := Measurable.of_eval fun k => measurable_pi_apply (i,k)
  have hi : Injective (fun k : ℕ => (i,k)) := fun a b e => congrArg Prod.snd e
  have result := blockSplit (Fin m) α (fun k => t k.succ - t k.castSucc)
    offset offsets_disjoint Ω P (F ∘ N) (G ∘ B)
    (mf.comp h.1.1) (h.1.2.2.2.1 i m t ht)
    (fun k => h.1.2.2.2.2 i _ _ (ht Fin.castSucc_lt_succ.le))
    (mg.comp h.2.1) (h.2.2.2.1.precomp hi)
    (fun k => h.2.2.2.2 (i,k)) (h.2.2.1.comp mf mg)
  apply result.congr
  filter_upwards [h.1.2.1] with ω hω
  have hx : Monotone (x (N ω)) := (hω i).2.1.comp ht
  have hx₀ : x (N ω) 0 = 0 := by simp [x, h₀, (hω i).1]
  funext k
  have e : offset (F (N ω)) k = x (N ω) k.castSucc :=
    recover_total hx₀ hx k.castSucc
  simp only [Function.comp_apply, e]
  exact split_sub (G (B ω)) (hx Fin.castSucc_lt_succ.le)

end TetrominoDeposition.Cell
