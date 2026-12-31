/-
Le Chen. Path counts and exponential bounds on the line. Book, Chapters 4, 13, 14 and 16.
-/
module

public import TetrominoDeposition.Cell.StickyEvent
public import TetrominoDeposition.Cell.PoissonFactorial

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {n : Counts} {b : Bits} {s r t : Time} {x y z : ℤ} {k : ℕ}

variable {w w' : Set Time} {cs : List ℤ} {q c : ℤ} {X : ClockField}

lemma sticky_prefix (hn : regular n) (b : Bits) {p : List ℤ × ℤ × ℤ}
    (hp : p ∈ stickyPaths n b s t y) (hk : k ≤ p.1.length) :
    ∃ l ∈ moveWords k, stair (fieldOf n b) s k (tracedSites l y) t := by
  have hs : regular (fun i => fieldOf n b (i,true)) := ((decomposition _ hn b).2 true).1
  have hw : p.1 ∈ moveWords p.1.length := route_word hp
  have he : p = wordValue y p.1 := route_value hp
  have hf := ((word_in_sticky hn b hw y s t).mp (show wordValue y p.1 ∈ stickyPaths n b s t y
    from he ▸ hp)).1
  have ht := visit_prefix ((visit_stair hs p.1 y s t).mpr hf) k
  have htake := word_take hw hk
  refine ⟨_,htake,?_⟩
  have hb := (visit_stair hs _ _ _ _).mp ht
  rwa [word_length htake] at hb

lemma sticky_tail (h : MarkedClocks α P N B) (hst : s ≤ t) (y : ℤ) (k : ℕ) :
    P.real (longSticky N B s t y k) ≤ (3*((fraction α * (t-s):Time):ℝ))^k / k.factorial := by
  let A l := orderEvent N B s k (tracedSites l y) t
  have hl : P.real (longSticky N B s t y k) ≤ P.real (⋃ l ∈ moveWords k, A l) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [regular_ae h.1] with ω hr
    rintro ⟨p,hp,hk⟩
    obtain ⟨l,hl,he⟩ := sticky_prefix hr (B ω) hp hk
    exact mem_biUnion hl he
  apply (hl.trans (measureReal_biUnion_finset_le _ _)).trans
  have hb (l) : P.real (A l) ≤ (((fraction α * (t-s):Time):ℝ))^k / k.factorial :=
    (visit_probability h hst k (tracedSites l y)).le.trans (poisson_factorial _ _)
  refine (Finset.sum_le_sum (s:=moveWords k) fun l _ => hb l).trans_eq ?_
  rw [Finset.sum_const,moveWords_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow,mul_div_assoc]

end TetrominoDeposition.Cell
