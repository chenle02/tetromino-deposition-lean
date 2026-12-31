/-
Le Chen. T:sh-order, I4a, following SQ1 Q4. Ordered finite scores and common-start
variation, Chapter 20. Adapted from Sh/Scales/Ordered.lean for the upright bar (move reward
3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.Exchange
public import TetrominoDeposition.Sh.Maxima
public import TetrominoDeposition.Ages.CommonVariation

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.UprightScales

open Graphical

variable {n : Counts} {b : Cell.Bits} {s t : Time} {ρ f q : ℝ} {i j x y : ℤ}

private lemma upgrade (hn : good n) (hst : s ≤ t) (ha : f ∈ valuesAt ρ n b s t x i) :
    ∃ v : ℝ, best ρ n b s t x i = ↑v ∧ f ≤ v := by
  have h := le_best hn hst ha
  obtain ⟨v, hv, _⟩ := optimal hn hst (ne_bot_of_gt ((WithBot.bot_lt_coe f).trans_le h))
  rw [hv, WithBot.coe_le_coe] at h
  exact ⟨v, hv, h⟩

lemma exchange_best (hn : good n) (hst : s ≤ t) (hij : i ≤ j) (hyx : y ≤ x)
    (ha : best ρ n b s t x i = ↑f) (hb : best ρ n b s t y j = ↑q) :
    ∃ c e : ℝ, best ρ n b s t y i = ↑c ∧ best ρ n b s t x j = ↑e ∧ f+q ≤ c+e := by
  obtain ⟨cs,hcs⟩ := ((best_coe hn hst).mp ha).1
  obtain ⟨ds,hds⟩ := ((best_coe hn hst).mp hb).1
  obtain ⟨a,d,ha',hd',he⟩ := exchange_moves hn.1 hij hyx hcs hds
  obtain ⟨u,hu,au⟩ := upgrade hn hst ha'
  obtain ⟨v,hv,dv⟩ := upgrade hn hst hd'
  exact ⟨u,v,hu,hv,he.symm.trans_le (add_le_add au dv)⟩

lemma run_best (ρ : ℝ) (b : Cell.Bits) (hn : good n) (hst : s ≤ t) (F : Profile ℝ) (i : ℤ) :
    (∀ x a, best ρ n b s t x i = ↑(a : ℝ) → F x + a ≤ run ρ n b s F t i) ∧
    ∃ x a, best ρ n b s t x i = ↑(a : ℝ) ∧ run ρ n b s F t i = F x + a := by
  have h := run_max (ρ := ρ) (b := b) (s := s) (t := t) (y := i) hn F
  have test : ∀ x a, best ρ n b s t x i = ↑(a : ℝ) → F x + a ≤ run ρ n b s F t i := by
    intro x a ha
    obtain ⟨cs,hcs⟩ := ((best_coe hn hst).mp ha).1
    exact h.2 ⟨x,a,cs,hcs,rfl⟩
  obtain ⟨x,v,cs,hcs,eq⟩ := h.1
  obtain ⟨u,hu,hvu⟩ := upgrade (ρ := ρ) (b := b) (i := i) (x := x) (f := v)
    hn hst ⟨cs,hcs⟩
  exact ⟨test,x,u,hu,le_antisymm (eq.trans_le (add_le_add le_rfl hvu)) (test x u hu)⟩

lemma ordered_best (ρ : ℝ) (b : Cell.Bits) (hn : good n) (hst : s ≤ t) :
    Ages.OrderedKernel (fun x (i : ℕ) (a : ℝ) => best ρ n b s t x i = ↑a) := by
  constructor
  · exact fun ha hb => WithBot.coe_inj.mp (ha.symm.trans hb)
  · intro x y i j a b' hij hyx ha hb
    exact exchange_best hn hst (by omega) hyx ha hb

lemma run_variation (hn : good n) (hst : s ≤ t) (F : Profile ℝ) (N : ℕ) (d : ℝ)
    (h₀ : ∃ p : ℝ, best ρ n b s t x 0 = ↑p ∧ run ρ n b s 0 t 0 - p ≤ d)
    (hN : ∃ p : ℝ, best ρ n b s t x N = ↑p ∧ run ρ n b s 0 t N - p ≤ d) :
    let U := fun i : ℕ => run ρ n b s F t i - run ρ n b s 0 t i
    (∑ i ∈ Finset.range N, |U (i+1) - U i|) ≤ U 0 + U N - 2 * F x + 4 * d := by
  have out (G : Profile ℝ) :
      Ages.OutputOn (fun x (i : ℕ) (a : ℝ) => best ρ n b s t x i = ↑a)
        G (fun i => run ρ n b s G t i) N := fun i _ => run_best ρ b hn hst G i
  exact Ages.common_start_variation (ordered_best ρ b hn hst) (out 0) (out F)
    (by simpa using h₀) hN

end TetrominoDeposition.Sh.UprightScales
