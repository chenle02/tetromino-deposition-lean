/-
Le Chen. Proof of D9 of plan (c): L:mix-options, the two witnesses and the six options at a
cut of positive weight, from the gradients and the witnesses (D2), the diameter (C10) and the
weights of D3. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.CutOptionsTarget
import TetrominoDeposition.Mix.CutDiscard
import TetrominoDeposition.Mix.CutEvent
import TetrominoDeposition.Mix.CutStays
import TetrominoDeposition.Mix.CutWitness.Paths
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

universe v

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Exchange

/-- **L:mix-options.** -/
theorem cutOptionsSupply : CutOptionsSupply.{v} := by
  intro HS HG HW HD HC HL a b R t₀ hR
  obtain ⟨c₁,C,T₀,hc₁,hC,-,hD⟩ := lists_tight HD
  refine ⟨min (1/4) (c₁/3),lt_min (by norm_num) (by linarith),
    (min_le_left _ _).trans_lt (by norm_num),?_⟩
  intro ρ ζ hρ hρ₀ hζ hζρ
  have hρ1 : ρ < 1/2 := (hρ₀.trans (min_le_left _ _)).trans_lt (by norm_num)
  have hζ1 : ζ < 1/2 := hζρ.trans_lt hρ1
  -- the powers, in order
  obtain ⟨c₂,hc₂,hnear⟩ := near_scales HS hR hc₁
  set c₃ := min 1 c₁ / 2 with hc₃
  have c30 : 0 < c₃ := half_pos (lt_min one_pos hc₁)
  obtain ⟨c₄,n₁,hc₄,hc₄₃,hn₁,hmass⟩ := options_mass HC HL hR hρ hρ1 hζ hζρ c30
  set c := min c₂ c₄ with hc
  have c0 : 0 < c := lt_min hc₂ hc₄
  have cc₄ : c ≤ c₄ := min_le_right _ _
  -- the sizes
  obtain ⟨n₂,-,hnear⟩ := hnear ρ ζ c hρ hρ1 (hρ₀.trans (min_le_right _ _)) hζ hζρ (min_le_left _ _)
  obtain ⟨n₃,-,hstart⟩ := starts_horizon HS hR.1 hR.2.1 hR.2.2.1 hζ
  obtain ⟨n₄,-,hfar⟩ := far_sites.{v} (J := 1) hζ hζ1
  obtain ⟨n₅,-,hevent⟩ := event_small HG HW hc₁ hC hζ hζ1
  choose N hN using stays_sizes HS hR hρ hρ1 c0
  refine ⟨c,max (max n₁ (max n₂ n₃)) (max (max n₄ n₅) (max ⌈t₀⌉₊ ⌈T₀⌉₊)),
    fun _ K _ _ w₀ => N K w₀,c0,hn₁.trans ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro S _ X hor good hG A hA n hn hhor g hg l hl F s B
  simp only [max_le_iff,Nat.ceil_le] at hn
  obtain ⟨⟨m1,m2,m3⟩,⟨m4,m5⟩,m6,m7⟩ := hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn₁.trans m1
  have hn0 : (0:ℝ) < n := by linarith
  have hα := X.pos
  set T := (n:ℝ) ^ (1 + ζ) with hT
  have hnT : (n:ℝ) ≤ T :=
    (Real.rpow_one (n:ℝ)).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
  have hh : 0 < hor n := pos_of_mul_pos_right (hhor ▸ hn0.trans_le hnT) hα.le
  obtain ⟨a1,a2,a3,a4⟩ := hnear S X A hA n m2
  have hl' : StartsIn T l := hstart S X n m3 (A n) (hA n m6) ρ g hg l hl
  set As := A (T ^ (1 - 1/4 : ℝ)) with hAs
  set w₁ := T ^ (-c₁) * A T ^ 2 with hw₁
  obtain ⟨t1,t2⟩ := hD S X T (A T) As (hor n) (m7.trans hnT) (hA T (m6.trans hnT)) (hA _ a1) hhor
    l hl'
  obtain ⟨hlog,hprob⟩ := hevent S X hor good hG n m5 hhor l hl' As w₁ t1 t2
  -- the discarded event and the set of pairs
  set bad := optionsBad X hor good n l T As w₁ with hbad
  set E := toMeasurable X.law bad with hE
  set t := (5 * Real.log (2 + n) ^ 3 + 5) / X.d with ht
  have off (ω) (h : ω ∉ E) := optionsBad_off X fun k => h (subset_toMeasurable X.law bad k)
  have hEm : MeasurableSet E := measurableSet_toMeasurable _ _
  have hEp : X.law.real E ≤ (n:ℝ) ^ (-c₃) := by
    rwa [measureReal_def,hE,measure_toMeasurable]
  have hZ : MeasurableSet (cutLost X hor good n l t) := cutLost_meas X hG hh.le
  have hZ0 := cutLost_null X hG hh.le hEm (fun ω hω => (off ω hω).2.2.2.1) B
  have down {x y : ℝ} (h : x ≤ y) : (n:ℝ) ^ (-y) ≤ (n:ℝ) ^ (-x) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg h)
  -- the conclusion at one cut
  have core : ∀ ω ∉ E, ∀ o ∈ B, (o,ω) ∉ cutLost X hor good n l t → 0 < s.weight o ω →
      CutOptions X hor n l ((n:ℝ) ^ (-c) * A ((n:ℝ) ^ (1 - ρ/2)) ^ 2) o ω := by
    intro ω hω o ho hz hw
    obtain ⟨g1,g2,g3,-,g5,g6⟩ := off ω hω
    have o1 : 0 < o.1 := pos_of_mul_pos_right ((Real.rpow_pos_of_pos hn0 _).trans_le ho.1) hα.le
    have o2 : o.1 ≤ hor n := ho.2.1.trans (by linarith)
    have hP := cutLost_off X hG hz o1.le o2 hw
    have hr : PriceSample.reachVal (X.N ω) (X.B ω) (hor n).toNNReal (hor n) l ≤ 31 * T := by
      have h1 : ¬ 31 * (X.α * hor n) < ((stickyFamily X hor good).sample n l).reach ω := g2
      rw [show ((stickyFamily X hor good).sample n l).reach ω =
        PriceSample.reachVal (X.N ω) (X.B ω) (hor n).toNNReal (hor n) l from ite_eq_left g1,
        hhor] at h1
      exact not_lt.mp h1
    exact ⟨CutWitness.paths_mono hP
      (div_le_div_of_nonneg_right hlog (CutWitness.root_pos X).le),
      fun Y hY => near_witness X hY hhor g3 hr hP g5 g6 a2 a3 a4⟩
  refine ⟨E,cutLost X hor good n l t,hEm,hEp.trans (down (cc₄.trans hc₄₃)),hZ,hZ0,core,?_,?_⟩
  · intro T' K Λ δ w₀ hT' hK _ hw₀ hnN ω hω o ho hz hw
    obtain ⟨n3,hsize⟩ := hN K w₀ hK hw₀ S X A hA n hnN
    exact motion_at X n3 hρ hζ hζ1 hhor hl' ho.2.2 hT' hsize hρ1 (core ω hω o ho hz hw).2
  · refine (hmass S X hor good hG A hA n m1 hhor g hg l hl E _ hEm hEp hZ hZ0 ?_).trans
      (ENNReal.ofReal_le_ofReal (down cc₄))
    filter_upwards [(hfar S X hor good hG n m4 hhor l (hhor ▸ hl')).2.2] with ω h hω
    exact h (off ω hω).2.1

end TetrominoDeposition.Mix
