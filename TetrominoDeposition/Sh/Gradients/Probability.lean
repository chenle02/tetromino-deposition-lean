/-
Le Chen. I12c. Choose the event and threshold before the desired polynomial order. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Gradients.Control

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Cuts.Gradient

open Graphical (Counts Time good Clocks)
open Shells
open Shells.Variables (Scales)
open Anchor (pre post Span)
open Witness (Datum)

universe u

variable {n : Counts} {a b c : Layer} {i j x y : ℤ} {d : Data} {S : Scales}
  {p q : History} {H t : Time} {v K R L : ℝ}

open Exchange.Weights (ell)

variable {C₀ c₀ C₅ P₅ C c B : ℝ}

lemma finish (h₀ : 2 ≤ C₀) (hP : 0 < P₅) (hC : 0 < C) (hc : 0 < c)
    (hB : 0 < B)
    (h : ∀ᶠ t : ℝ in atTop, ∀ d : Data, d.n = t → d.Allowed S C₀ c₀ →
      Test.{u} (fun n => d.Simultaneous n C₅ P₅ (P₅+1))
        (C * Real.exp (-c*t) + errors B (radius C₀ t))) :
    GradientBound.{u} S C₀ c₀ C₅ P₅ := by
  obtain ⟨M,hm⟩ := eventually_atTop.1 h
  have ev (d : Data) : ∃ A : Set Counts, MeasurableSet A ∧
      (d.Allowed S C₀ c₀ → ∀ n, good n → n ∈ A → d.Simultaneous n C₅ P₅ (P₅+1)) ∧
      (M ≤ d.n → d.Allowed S C₀ c₀ →
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts), Clocks P N → P.real {ω | N ω ∉ A} ≤
            C * Real.exp (-c*d.n) + errors B (radius C₀ d.n)) := by
    by_cases hd : M ≤ d.n ∧ d.Allowed S C₀ c₀
    · obtain ⟨A,hA,ha,hb⟩ := hm d.n hd.1 d rfl hd.2
      exact ⟨A,hA,fun _ => ha,fun _ _ => hb⟩
    exact ⟨∅,MeasurableSet.empty,fun _ _ _ he => he.elim,
      fun h₁ h₂ => (hd ⟨h₁,h₂⟩).elim⟩
  choose G hg ha hb using ev
  refine ⟨P₅+1,G,by linarith,fun d => ⟨hg d,ha d⟩,?_⟩
  intro J hJ
  have ht : ∀ᶠ t : ℝ in atTop, Real.exp (-c*t) ≤ t^(-J) := by
    filter_upwards [(isLittleO_exp_neg_mul_rpow_atTop hc (-J)).bound one_pos,
      eventually_ge_atTop (0:ℝ)] with t ht h₁
    rwa [one_mul,Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg (by positivity)] at ht
  obtain ⟨n₀,hN⟩ := eventually_atTop.1 (ht.and (rare hB h₀ hJ))
  refine ⟨C+(B+30),max 1 (max M n₀),by positivity,le_max_left _ _,?_⟩
  intro d hd had Ω _ P _ N hN'
  obtain ⟨hm',hn⟩ := max_le_iff.mp (max_le_iff.mp hd).2
  obtain ⟨hu,hv⟩ := hN d.n hn
  rw [add_mul]
  exact (hb d hm' had Ω P N hN').trans (add_le_add (mul_le_mul_of_nonneg_left hu hC.le) hv)

lemma gradients (U : UprightPaths.{u}) (s : Witness.Strict) (pc : Witness.PriceCap)
    (ps : Witness.Paths) {g : ℝ → ℝ} (hs : S.Physical g)
    (ho : Intervals.{u} S (g 0)) (hz : SizeTails.{u} S) : Gradients.{u} S := by
  intro C₀ c₀ h₀ hc₀
  obtain ⟨C,c,M,hC,hc,_,h⟩ := size_test U hz h₀ hc₀
  obtain ⟨A,B,E,hB,hE,hf⟩ := uniform U hs ho
  refine ⟨C+1,by linarith,?_⟩
  intro C₅ h₅
  refine ⟨((A+1:ℕ):ℝ),by positivity,finish h₀ (by positivity) hC hc hE ?_⟩
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop (C₅+8),
    log_limit.eventually_ge_atTop 40,transfer h₀ hB A,(limit h₀).eventually hf]
    with t hm hn hl ht hu d he ha
  subst t
  refine combine (h C₅ h₅ d hm ha) hu ?_
  intro n _ hr hq
  exact simultaneous U s pc ps h₀ (by linarith) (by positivity) ha hn hl ht hr hq

end TetrominoDeposition.Sh.Upright.Cuts.Gradient
