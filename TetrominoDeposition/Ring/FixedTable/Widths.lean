/-
Le Chen. The last launches give the lower width at fixed count. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.FixedTable.Noise
public import TetrominoDeposition.Ring.PoissonEstimates.Settings
public import TetrominoDeposition.Ring.PoissonEstimates.Range
public import TetrominoDeposition.Ring.CountRange.Target
public import TetrominoDeposition.Ring.FinalCount.Closure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function

namespace TetrominoDeposition.Ring.FixedTable

open Graphical Crossover PoissonEstimates
attribute [local instance] Lift.wordSpace Lift.wordSingleton

/-- The first range moment controls the input to the last launches.
The second bounds the output width, uniformly in the count. -/
lemma wide.{u} (range : CountRange.{u}) (d : Data)
    (noise : ∀ η : ℝ, 0 < η → ∃ s : ℝ, ∀ t : ℝ, s ≤ t → Real.sqrt t / (d.B t)^2 ≤ η)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (L₀ : ℕ) (c C : ℝ), 6 ≤ L₀ ∧ 0 < c ∧ 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), Valid d P N M →
        ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ T : ℝ, d.t₀ ≤ T → (d.B T)^2 = (L:ℝ) →
          (∀ r : Time, prefixLaw d.α P (fun ω => Lift.word L (N ω) (M ω) r) r) →
          ∀ (S : Type u) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
            (Z : S → Stream L), IID Q (letterLaw L (Cell.cellLaw d.α)) Z →
            ∀ n : ℕ, let H := fun ξ => height (Z ξ) n
              Statistics Q H → ε*T ≤ (n:ℝ)/L →
              bounds c C (∫ ξ, widthSq (H ξ) ∂Q) (L:ℝ) := by
  have arr := (range d.α d.ha).2 d.B d.t₀ d.a d.b d.R d.F d.c d.hr
    d.hab d.hb d.hu d.hF d.hc d.C d.p d.hC d.hp
  obtain ⟨m,U,hm,hU,one⟩ := arr 1 le_rfl
  obtain ⟨n,V,_,hV,two⟩ := arr 2 (by norm_num)
  obtain ⟨o,D,_,hD,sep⟩ :=
    (finalCount.{u} d.α d.ha).2 d.B d.t₀ d.a d.R d.F d.c d.hr
      d.hF d.hc d.C d.p d.hC d.hp d.δ d.t₁ d.q d.hδ d.hq (at_match d.hr noise) U ε hU.le hε
  refine ⟨max m (max n o), D^2 / 8, V^2, hm.trans (le_max_left _ _),
    by positivity, pow_pos hV _, ?_⟩
  intro Ω _ P _ N M v L _ hL T ht he law S _ Q _ Z hz j H hs hlarge
  obtain ⟨hl,hl'⟩ := max_le_iff.mp hL
  obtain ⟨hl₂,hl₃⟩ := max_le_iff.mp hl'
  constructor
  · have far := sep Ω P N M v.hm v.pen v.one v.short L hl₃ T ht he law S Q Z hz
    have pre := one Ω P N M v.hm v.pen v.join L hl T ht he law S Q Z hz
    simp only [ENNReal.ofReal_one] at pre
    have h := far (fun i => mean_upper (pre i).2.1 (pre i).2.2) j hlarge
    rw [div_mul_eq_mul_div]
    apply ((pairWidth.{u} L).2.2 S Q H hs.2.2.1).2 (hm.trans hl) D hD.le
    intro x y hxy
    have ha : Real.sqrt (L:ℝ) = d.B T := by
      rw [← he, Real.sqrt_sq (d.hr.2.2.2.1 T ht).le]
    rw [ha]
    exact (h x y hxy).2
  · have bound := two Ω P N M v.hm v.pen v.join L hl₂ T ht he law S Q Z hz j
    simp only [ENNReal.ofReal_ofNat] at bound
    have hu := width_upper hs bound.2.1 bound.2.2
    rwa [mul_pow,he] at hu

end TetrominoDeposition.Ring.FixedTable
