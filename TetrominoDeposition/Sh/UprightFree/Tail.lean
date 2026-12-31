/-
Le Chen. T:sh-order, I11b, P:sh-bar-count A2. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightFree.Compare
public import TetrominoDeposition.Sh.UprightFree.Attain
public import TetrominoDeposition.Sh.UprightFree.ReaderValue

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.A2

open Graphical Shells Shells.Variables

universe u

/-- Apply the first clause of I9a to the singleton at the first site.
The endpoint of the earned word is free, as required by that clause. -/
lemma fixed_anchor {S : Scales} {v : ℝ} (ht : FixedTails.{u} v S.B) :
    ∃ C c t₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ t₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N → ∀ T : Time, t₀ ≤ (T:ℝ) → ∀ x : ℤ, ∀ r : ℝ, 1 ≤ r →
        P.real {ω | High S v T x r (N ω)} ≤ C * Real.exp (-(c*r)) := by
  obtain ⟨C,c,t₀,hC,hc,h₀,h⟩ := ht
  refine ⟨C,c,t₀,hC,hc,h₀,?_⟩
  intro Ω _ P _ N hn T hT x r hr
  refine (measureReal_mono ?_).trans ((h Ω P N hn T hT r hr).1 {x} ?_)
  · rintro ω ⟨d,hd,y,q,hq,hv⟩
    exact ⟨d,hd,x,rfl,y,q,hq,hv⟩
  · rintro i hi j hj
    rw [mem_singleton_iff.mp hi,mem_singleton_iff.mp hj,sub_self,abs_zero]
    positivity

/-- Test at h−1 to include equality at h and keep a strict comparison
at the deterministic cuts. The constant is independent of the clock law. -/
lemma strict_tests (hp : UprightPaths.{u}) {S : Scales} {g : ℝ → ℝ}
    (hg : S.Physical g) (ht : FixedTails.{u} (g 0) S.B) (hc : OneScale.{u} (g 0) S) :
    ∃ K c₁ c₂ s₁ : ℝ, 1 ≤ K ∧ 0 < c₁ ∧ 0 < c₂ ∧ S.t₀ ≤ s₁ ∧
    ∀ s : ℝ, s₁ ≤ s → ∀ (e : Time) (z i j : ℤ),
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ h : ℝ,
      P.real {ω | SomeHit S (g 0) e s z i j ((h-1)*S.B s) (N ω)} ≤
        min 1 (K * Real.exp (-c₁*h-c₂*|(i:ℝ)-j|)) := by
  obtain ⟨C,c,t₀,hC,hc',_,upper⟩ := fixed_anchor (S := S) ht
  obtain ⟨L,s₀,h₀,H⟩ := bridges hc
  obtain ⟨K,hK,hbound⟩ := absorb_tail (L := L) hC hc'
  refine ⟨K,c/2,c/8,max s₀ t₀,hK,by positivity,by positivity,h₀.trans (le_max_left _ _),?_⟩
  intro s hs e z i j Ω _ P _ N hn h
  obtain ⟨hs₀,ht₀⟩ := max_le_iff.mp hs
  have hs' := zero_lt_one.trans_le ((hg.t₀_ge.trans h₀).trans hs₀)
  let T := (2*s).toNNReal
  have hT : (T:ℝ) = 2*s := Real.coe_toNNReal _ (by positivity)
  refine hbound _ _ _ measureReal_le_one ?_
  intro hb
  obtain ⟨F,hf,hr,hhalf⟩ := H s hs₀ z i
  refine (hit_bound (e := e) hp hg (h₀.trans hs₀) hT hb hn hf hr
    (fun l => hhalf Ω P _ (elapsed_clocks hn (clock l)))).trans ?_
  exact mul_le_mul_of_nonneg_left (upper Ω P _ (elapsed_clocks hn e) T
    (by rw [hT]; linarith only [ht₀,hs']) _ _ hb) (by norm_num)

end TetrominoDeposition.Sh.Upright.A2
