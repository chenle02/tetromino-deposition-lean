/-
Le Chen. The tests of the local cover: one comparison at a level, and the two straight scores
at the first scale. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.CoverChain
public import TetrominoDeposition.Cell.SpatialComparisonClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Cell

open Graphical

universe v

namespace Competition

open SpatialTest

/-- `SpatialComparison` with its two constants named. -/
def ComparisonWith (α : unitInterval) (C c : ℝ) : Prop :=
  ∀ (t l₁ l₂ : Time), let S := min l₁ l₂; let T := max l₁ l₂
  1 ≤ S → T ≤ t → ∀ (i : ℤ) (w β z : ℝ), -(1/2) ≤ w → w < β → β < z → z ≤ 1/2 →
  ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 →
    ∃ F : Set ClockField, IsLocal (box t T i (C * T)) F ∧
      ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
        let v := velocity P N (marks ∘ B)
        Δ ≤ min (β - w) (z - β) * (secant v β z - secant v w β) →
          (∀ᵐ ω ∂P, slopeAt (N ω) (B ω) t l₂ z i < slopeAt (N ω) (B ω) t l₁ w i →
            fieldOf (N ω) (B ω) ∈ F) ∧
          P.real {ω | fieldOf (N ω) (B ω) ∈ F} ≤
            C * (1+(S:ℝ))^2 * Real.exp (-(c * (S:ℝ)^2 * Δ^2 / T))

variable {α : unitInterval} {C₀ c₀ : ℝ} {V : ℝ → ℝ}

/-- The comparison between the ages min(s,S₁) and min(s,S₂), with either one
at the lower slope. When s ≤ S₁ the ages agree and the test is empty. -/
lemma level_test (H : ComparisonWith.{v} α C₀ c₀) (hC₀ : 0 < C₀) (hc₀ : 0 < c₀)
    (hV : ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B → velocity P N (marks ∘ B) = V)
    {s S₁ S₂ : Time} (h12 : S₁ ≤ S₂) (hS : 1 ≤ S₁) {l₁ l₂ : Time}
    (hl : (l₁ = min s S₁ ∧ l₂ = min s S₂) ∨ (l₁ = min s S₂ ∧ l₂ = min s S₁)) (i : ℤ)
    {w β z Δ : ℝ} (h₁ : -(1/2) ≤ w) (h₂ : w < β) (h₃ : β < z) (h₄ : z ≤ 1/2)
    (hΔ : 0 < Δ) (hΔ₁ : Δ ≤ 1)
    (hgap : Δ ≤ min (β - w) (z - β) * (secant V β z - secant V w β)) :
    ∃ F : Set ClockField, IsLocal (box s (min s S₂) i (C₀ * (min s S₂ : Time))) F ∧
      ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
        (∀ᵐ ω ∂P, slopeAt (N ω) (B ω) s l₂ z i < slopeAt (N ω) (B ω) s l₁ w i →
          fieldOf (N ω) (B ω) ∈ F) ∧
        P.real {ω | fieldOf (N ω) (B ω) ∈ F} ≤
          C₀ * (1+(S₁:ℝ))^2 * Real.exp (-(c₀ * (S₁:ℝ)^2 * Δ^2 / S₂)) := by
  by_cases hs : S₁ < s
  · have e₁ : min s S₁ = S₁ := min_eq_right hs.le
    have hm : S₁ ≤ min s S₂ := le_min hs.le h12
    have emin : min l₁ l₂ = S₁ := by
      rcases hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [e₁, min_eq_left hm]
      · rw [e₁, min_eq_right hm]
    have emax : max l₁ l₂ = min s S₂ := by
      rcases hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [e₁, max_eq_right hm]
      · rw [e₁, max_eq_left hm]
    have h := H s l₁ l₂
    simp only [emin, emax] at h
    obtain ⟨F,hF,hP⟩ := h hS (min_le_left _ _) i w β z h₁ h₂ h₃ h₄ Δ hΔ hΔ₁
    refine ⟨F,hF,fun Ω _ P _ N B hc => ?_⟩
    have g := hP Ω P N B hc
    rw [hV Ω P N B hc] at g
    obtain ⟨g₁,g₂⟩ := g hgap
    refine ⟨g₁,g₂.trans ?_⟩
    have hmS : ((min s S₂ : Time):ℝ) ≤ S₂ := by exact_mod_cast min_le_right s S₂
    have hmp : (0:ℝ) < (min s S₂ : Time) :=
      lt_of_lt_of_le one_pos (by exact_mod_cast hS.trans hm)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) hmp hmS
  · rw [not_lt] at hs
    have e₁ : min s S₁ = s := min_eq_left hs
    have e₂ : min s S₂ = s := min_eq_left (hs.trans h12)
    have el : l₁ = s ∧ l₂ = s := by
      rcases hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨by simp [e₁, e₂],by simp [e₁, e₂]⟩
    refine ⟨∅,isLocal_empty _,fun Ω _ P _ N B hc => ⟨?_,?_⟩⟩
    · filter_upwards [(depth_and_good hc.1).2] with ω hn hlt
      rw [el.1, el.2] at hlt
      exact absurd hlt (not_lt.2 (slope_mono hn _ _ _ (h₂.trans h₃).le _))
    · have e : {ω | fieldOf (N ω) (B ω) ∈ (∅ : Set ClockField)} = ∅ := rfl
      rw [e, measureReal_empty]
      positivity

/-- The two straight scores at the sites i and i+n, at slopes ±σ over the last
L units, tested against their means m. -/
lemma final_test (hα : 0 < (α:ℝ)) {m : ℝ → Time → ℝ}
    (hm : ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B → ∀ u T,
      ∫ ω, scoreFromZero N (marks ∘ B) .output u 0 T ω ∂P = m u T)
    (s L : Time) (hL : L ≤ s) (i : ℤ) (n : ℕ) {σ r Y : ℝ} (hσ : |σ| ≤ 1/2) (hr : 0 ≤ r)
    (hY : 1 ≤ Y) (hLY : (L:ℝ) ≤ Y) :
    ∃ F : Set ClockField, IsLocal (box s L i (n + 4*(⌈73*Y⌉₊ : ℝ))) F ∧
      ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
        (∀ᵐ ω ∂P, (∃ z ∈ ({i,i+n} : Finset ℤ), ∃ τ ∈ ({σ,-σ} : Finset ℝ), r ≤
            |lineScore (N ω) (marks (B ω)) z ⟨(s-L,s),tsub_le_self⟩ .output τ - m τ (s-(s-L))|) →
          fieldOf (N ω) (B ω) ∈ F) ∧
        P.real {ω | fieldOf (N ω) (B ω) ∈ F} ≤ 2*Real.exp (-Y) +
          8*Real.exp (-(min (r^2/(1+Y)) r)/(4*(gainBound α (1/2))^2)) := by
  classical
  let k := ⌈73*Y⌉₊
  let Λ := Finset.Icc (i - 4*k) (i + n + 4*k)
  let A := box s L i (n + 4*(k:ℝ))
  let O : Finset ℤ := {i,i+n}
  let U : Finset ℝ := {σ,-σ}
  let BadF : List Letter → List Letter → Prop := fun W _ =>
    (∃ z ∈ O, deep k z W) ∨ ∃ z ∈ O, ∃ τ ∈ U, r ≤ |excess W τ z - m τ (s-(s-L))|
  have hA : ∀ p : Tag, p.1 ∈ Λ → Ioc (s-L) s ⊆ A p := by
    intro p hp v hv
    rw [Finset.mem_Icc] at hp
    refine ⟨?_,hv.1,hv.2⟩
    have a₁ : ((i:ℝ) - 4*k) ≤ p.1 := by exact_mod_cast hp.1
    have a₂ : (p.1:ℝ) ≤ i + n + 4*k := by exact_mod_cast hp.2
    rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hΛ : ∀ z ∈ O, Finset.Icc (z - 4*k) (z + 4*k) ⊆ Λ := by
    intro z hz y hy
    rw [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [Finset.mem_Icc] at hy
    exact Finset.mem_Icc.2 (by omega)
  refine ⟨{x | BadF (boxLetters (s-L) s Λ (region A x)) (boxLetters (s-L) s Λ (region A x))},
    words_local A _ _ _ _ _ _ _,fun Ω _ P _ N B h => ⟨?_,?_⟩⟩
  · filter_upwards [(depth_and_good h.1).2] with ω hn hex
    obtain ⟨Lk,hLk,_⟩ := schedule_exists hn.1 (s-L) s Λ
    rw [word_read hn.1 (B ω) tsub_le_self hA hLk]
    obtain ⟨z,hz,τ,hτ,hge⟩ := hex
    by_cases hc : chain (N ω) (s-L) k z (Ioc (s-L) s)
    · exact Or.inl ⟨z,hz,(depth_word hn.1 (B ω) hLk (hΛ z hz)).1 hc⟩
    · refine Or.inr ⟨z,hz,τ,hτ,?_⟩
      rw [excess, ← flow_word hn tsub_le_self (B ω) hLk (hΛ z hz) hc,
        run_score hn _ tsub_le_self z τ]
      exact hge
  · let D₁ : ℤ → Set Ω := fun z => {ω | chain (N ω) (s-L) k z (Ioc (s-L) s)}
    let R₁ : ℤ × ℝ → Set Ω := fun p => {ω | r ≤
      |lineScore (N ω) (marks (B ω)) p.1 ⟨(s-L,s),tsub_le_self⟩ .output p.2 -
        ∫ ω, scoreFromZero N (marks ∘ B) .output p.2 0 (s-(s-L)) ω ∂P|}
    have hsub : ∀ᵐ ω ∂P, fieldOf (N ω) (B ω) ∈
        {x | BadF (boxLetters (s-L) s Λ (region A x)) (boxLetters (s-L) s Λ (region A x))} →
        ω ∈ (⋃ z ∈ O, D₁ z) ∪ ⋃ p ∈ O ×ˢ U, R₁ p := by
      filter_upwards [(depth_and_good h.1).2] with ω hn hb
      obtain ⟨Lk,hLk,_⟩ := schedule_exists hn.1 (s-L) s Λ
      change BadF (boxLetters (s-L) s Λ (region A (fieldOf (N ω) (B ω))))
        (boxLetters (s-L) s Λ (region A (fieldOf (N ω) (B ω)))) at hb
      rw [word_read hn.1 (B ω) tsub_le_self hA hLk] at hb
      by_contra hx
      simp only [mem_union, mem_iUnion, not_or, not_exists, exists_prop, not_and] at hx
      obtain ⟨c₁,c₂⟩ := hx
      rcases hb with ⟨z,hz,g⟩|⟨z,hz,τ,hτ,g⟩
      · exact c₁ z hz ((depth_word hn.1 (B ω) hLk (hΛ z hz)).2 g)
      · rw [excess, ← flow_word hn tsub_le_self (B ω) hLk (hΛ z hz) (c₁ z hz),
          run_score hn _ tsub_le_self z τ, ← hm Ω P N B h τ (s-(s-L))] at g
        exact c₂ (z,τ) (Finset.mem_product.2 ⟨hz,hτ⟩) g
    have dur : (((s-(s-L) : Time)):ℝ) ≤ Y := by
      rw [tsub_tsub_cancel_of_le hL]; exact hLY
    have hY₀ : 0 < Y := by linarith
    have d₁ : ∀ z ∈ O, P.real (D₁ z) ≤ Real.exp (-Y) := fun z _ =>
      depth_tail h tsub_le_self z (T:=Y) (by
        rw [NNReal.coe_sub hL]; linarith) hY₀ (Nat.le_ceil _)
    have r₁ : ∀ p ∈ O ×ˢ U, P.real (R₁ p) ≤
        2*Real.exp (-(min (r^2/(1+Y)) r)/(4*(gainBound α (1/2))^2)) := by
      intro p hp
      have hτ : |p.2| ≤ 1/2 := by
        rcases Finset.mem_insert.1 (Finset.mem_product.1 hp).2 with g|g
        · rw [g]; exact hσ
        · rw [Finset.mem_singleton.1 g, abs_neg]; exact hσ
      refine (window_tail h hα tsub_le_self p.1 hτ hr).trans ?_
      have hG : (0:ℝ) < 4*(gainBound α (1/2))^2 := by
        have := gainBound_ge α (show (0:ℝ) ≤ 1/2 by norm_num); positivity
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
      rw [neg_div, neg_div]
      refine neg_le_neg (div_le_div_of_nonneg_right ?_ hG.le)
      exact min_le_min (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by linarith)) le_rfl
    have cO : (O.card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
    have cU : (U.card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
    have u₁ := union_real (P:=P) O D₁ d₁
    have u₂ := union_real (P:=P) (O ×ˢ U) R₁ r₁
    rw [Finset.card_product] at u₂
    push_cast at u₂
    have e₁ := Real.exp_pos (-Y)
    have e₂ := Real.exp_pos (-(min (r^2/(1+Y)) r)/(4*(gainBound α (1/2))^2))
    have v₁ : (O.card:ℝ) * Real.exp (-Y) ≤ 2*Real.exp (-Y) := by gcongr
    have v₂ : (O.card:ℝ) * U.card *
        (2*Real.exp (-(min (r^2/(1+Y)) r)/(4*(gainBound α (1/2))^2))) ≤
        2*2*(2*Real.exp (-(min (r^2/(1+Y)) r)/(4*(gainBound α (1/2))^2))) := by gcongr
    refine (real_event_le hsub).trans ((measureReal_union_le _ _).trans ?_)
    linarith

end Competition

end TetrominoDeposition.Cell
