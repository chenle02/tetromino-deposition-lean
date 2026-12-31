/-
Le Chen. T:sh-order, II. Simultaneous full-window tests in anchor units. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.PhysicalScale.Tilt

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.PhysicalScale

open Graphical Cell

universe u

variable {g B : ℝ → ℝ}

lemma properties (h : AnchorInverse g B) : PhysicalScaleProps g B := by
  have hp : ∀ t, 0 < t → 0 < B t := fun t ht => (h.1 t ht).1
  refine ⟨hp,h.2.1,h.2.2.1.monotoneOn,h.2.2.2.1,fun t ht => (h.1 t ht).2.1,?_⟩
  intro s t hs ht
  rw [Real.sqrt_eq_rpow]
  exact Duration.upper_ratio hp h.2.2.2.2 hs ht

lemma upper_test {n : Counts} (hn : good n) {t : Time} {z u v b : ℝ}
    (hw : ¬ inverseExcess n t {y : ℤ | |(y:ℝ)-z| ≤ b ^ 2} v b u) :
    sqPenWinPred n M v b u 0 t z := by
  rintro x y q hy ⟨cs,hr⟩
  have hx : (q:ℝ) ∈ valuesAt 1 n Sh.full 0 t x y := ⟨cs,hr.move⟩
  have hg := (((pathMaxima 1 one_mem).2 n hn Sh.full).2 0 t bot_le y).2.2.1 x
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp
    (mt hg.1.mp (Set.ne_empty_iff_nonempty.mpr ⟨_,hx⟩))
  have hle := ((hg.2.1 a).mp ha.symm).2 hx
  have h₁ := le_of_not_gt fun h => hw ⟨0,bot_le,y,hy,x,a,ha.symm,h⟩
  exact (add_le_add (sub_le_sub hle le_rfl) le_rfl).trans h₁

lemma windows {C c t₀ : ℝ} (hC : 0 < C) (hc : 0 < c)
    (h : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → AnchorInverseTails P N (g 0) B C c t₀) :
    Windows.{u} g B := by
  refine ⟨t₀,C+C,c,by positivity,hc,?_⟩
  intro Ω _ P _ N hn t ht z u hu
  obtain ⟨h₁,h₂⟩ := h Ω P N hn t ht t le_rfl u hu
  specialize h₁ {y : ℤ | |(y:ℝ)-z| ≤ B t ^ 2} (by
    intro i hi j hj
    simp only [Set.mem_ofPred_eq] at hi hj
    obtain ⟨a,b⟩ := abs_le.mp hi
    obtain ⟨d,e⟩ := abs_le.mp hj
    rw [abs_le]
    constructor <;> linarith only [a,b,d,e])
  specialize h₂ 0
  rw [add_mul]
  refine (real_event_le ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add h₁.2 h₂.2))
  filter_upwards [search_event hn] with ω hw hbad
  by_contra hgood
  have hG := not_or.mp (show ¬ (_ ∨ _) from hgood)
  apply hbad
  refine ⟨upper_test hw.1 hG.1,?_⟩
  have he := (scoreMaxima 1 one_mem _ hw.1 Sh.full 0 (initialWindow t) 0).1
  simp only [initialWindow,zero_mul,sub_zero] at he ⊢
  rw [← he]
  exact le_of_not_gt hG.2

lemma flat_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {v t₀ C c : ℝ} (hn : Clocks P N) (h : WindowTail P N v B t₀ C c)
    (t : Time) (ht : t₀ ≤ (t:ℝ)) (hpos : 0 < B t) (z : ℝ) (hz : 1 ≤ z) :
    P.real {ω | z*B t < |anchorScore N t 0 0 ω - (t:ℝ)*v|} ≤ C * Real.exp (-(c*z)) := by
  refine (real_event_le ?_).trans (h t ht 0 z hz)
  filter_upwards [search_event hn] with ω hw hb htest
  obtain ⟨x,q,hq,he⟩ := attain hw.1 (initialWindow t) 0 0
  have h₁ := htest.1 x 0 q (by simp [sq_nonneg]) hq
  have h₂ := htest.2
  simp only [Int.cast_zero,sub_zero,NNReal.coe_zero,zero_mul,add_zero] at h₁ he
  apply not_lt_of_ge _ hb
  unfold anchorScore
  rw [abs_le]
  have h₃ : 0 ≤ |(x:ℝ)| / (2*B t) := by positivity
  constructor <;> linarith only [he,h₁,h₂,h₃]

end TetrominoDeposition.Sh.PhysicalScale
