/-
Le Chen. A steep lower bound for all paths with one end in a given bin. Book, Chapter 16.
The exponential tail of E:tt-compact replaces the count of ordered sites.
-/
module

public import TetrominoDeposition.Shells.Costs.BandUpper
public import TetrominoDeposition.Shells.Tilted.FreeEnd

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Costs

open Graphical (Counts)
open Variables (Scales)

universe u

lemma sum_two_sided {q : ℝ} (hq : 0 < q) :
    ∃ A : ℝ, 0 < A ∧ ∀ y K : ℝ, 1 ≤ K →
      Summable (fun k : ℤ => Real.exp (-(y+q*|(k:ℝ)| * K))) ∧
      ∑' k : ℤ, Real.exp (-(y+q*|(k:ℝ)| * K)) ≤ A*Real.exp (-y) := by
  have h₀ : Summable fun k : ℤ => Real.exp (-(q*|(k:ℝ)|)) := by
    have hn : Summable fun n : ℕ => Real.exp (-(q*n)) := by
      have := Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hq)
      refine this.congr fun n => ?_
      congr 1; ring
    refine Summable.of_nat_of_neg ?_ ?_
    · refine hn.congr fun n => ?_
      simp
    · refine hn.congr fun n => ?_
      simp
  refine ⟨∑' k : ℤ, Real.exp (-(q*|(k:ℝ)|)),
    h₀.tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _),fun y K hK => ?_⟩
  have h₁ : ∀ k : ℤ, Real.exp (-(y+q*|(k:ℝ)| * K)) ≤
      Real.exp (-(q*|(k:ℝ)|))*Real.exp (-y) := fun k => by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have := le_mul_of_one_le_right (by positivity : 0 ≤ q*|(k:ℝ)|) hK
    linarith only [this]
  have h₂ := h₀.mul_right (Real.exp (-y))
  have h₃ := Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) h₁ h₂
  exact ⟨h₃,(h₃.tsum_le_tsum h₁ h₂).trans (le_of_eq tsum_mul_right)⟩

/-- One of the two ends is within D K W_r of z. The other one is free. -/
theorem either_end {α : unitInterval} (hα : 0 < (α:ℝ)) {S : Scales} {v : ℝ → ℝ}
    (hS : S.Physical v) (hF : Cell.FixedTailBounds.{u} α v S.B)
    {D P₀ : ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P₀) :
    ∃ C r₀ : ℝ, 0 < C ∧ S.t₀ ≤ r₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        let f := Prod.map (Cell.stored N M) (Cell.stored N M)
        ∀ K r a z y : ℝ, 1 ≤ K → r₀ ≤ r → 0 ≤ y →
          (P.prod P).real {w | ¬ ∀ q : History, Diameter.panel a (K*r) (f w) q →
            (|(q.start:ℝ)-z| ≤ D*K*S.B r^2 ∨ |(q.finish:ℝ)-z| ≤ D*K*S.B r^2) →
              P₀*|(q.displacement:ℝ)|/S.B r-C*(K+y)*S.B r ≤ q.cost (v 0)} ≤
                C*Real.exp (-y) := by
  obtain ⟨C,r₀,hC,hr₀,hp⟩ := Tilted.free_upper hα hS hF (D := 1) (P₀ := P₀) zero_le_one hP
  obtain ⟨A,hA,hsum⟩ := sum_two_sided (q := 1/C) (by positivity)
  refine ⟨max (C*A) (C+2+D),r₀,by positivity,hr₀,fun Ω _ P _ N M hm => ?_⟩
  intro f K r a z y hK hr hy
  have hK₀ : 0 < K := by linarith only [hK]
  have ht : 0 < r := (lt_of_lt_of_le one_pos hS.t₀_ge).trans_le (hr₀.trans hr)
  have hB := hS.pos r ht
  have hW : 0 < S.B r^2 := pow_pos hB 2
  let w₀ := K*S.B r^2
  have hw₀ : 0 < w₀ := mul_pos hK₀ hW
  let E : ℤ → Set (Ω × Ω) := fun k => {w | ¬ ∀ q : History, Diameter.panel a (K*r) (f w) q →
    |(q.start:ℝ)-(z+k*w₀)| ≤ 1*K*S.W r → ∀ p : ℝ, |p| ≤ P₀ →
      p*q.displacement/S.W r-q.cost (v 0)/S.B r ≤
        C*(K+(y+1/C*|(k:ℝ)| * K))-|(q.displacement:ℝ)|/S.W r}
  have hE : ∀ k, (P.prod P).real (E k) ≤ C*Real.exp (-(y+1/C*|(k:ℝ)| * K)) := fun k =>
    hp Ω P N M hm K r a (z+k*w₀) (y+1/C*|(k:ℝ)| * K) hK hr (by positivity)
  obtain ⟨hs₁,hs₂⟩ := hsum y K hK
  have hs₃ := hs₁.mul_left C
  have incl : {w | ¬ ∀ q : History, Diameter.panel a (K*r) (f w) q →
      (|(q.start:ℝ)-z| ≤ D*K*S.B r^2 ∨ |(q.finish:ℝ)-z| ≤ D*K*S.B r^2) →
        P₀*|(q.displacement:ℝ)|/S.B r-max (C*A) (C+2+D)*(K+y)*S.B r ≤ q.cost (v 0)} ⊆
      ⋃ k, E k := by
    intro w hw
    by_contra hn
    refine hw fun q hq he => ?_
    let k : ℤ := ⌊((q.start:ℝ)-z)/w₀⌋
    have k₁ : (k:ℝ)*w₀ ≤ q.start-z := (le_div_iff₀ hw₀).mp (Int.floor_le _)
    have k₂ : (q.start:ℝ)-z < (k+1)*w₀ := (div_lt_iff₀ hw₀).mp (Int.lt_floor_add_one _)
    have hnk : w ∉ E k := fun hh => hn (mem_iUnion.mpr ⟨k,hh⟩)
    have g := not_not.mp hnk q hq (by
      change |(q.start:ℝ)-(z+k*w₀)| ≤ 1*K*S.B r^2
      rw [abs_le,one_mul]
      constructor <;> [linarith only [k₁,hw₀]; linarith only [k₂]])
    let d := |(q.displacement:ℝ)|
    -- the sign of the displacement
    have g' : P₀*d/S.B r^2-q.cost (v 0)/S.B r ≤
        C*(K+(y+1/C*|(k:ℝ)| * K))-d/S.B r^2 := by
      rcases abs_choice (q.displacement:ℝ) with h | h
      · have := g P₀ (by rw [abs_of_nonneg hP])
        simp only [d]; rw [h]
        rwa [h] at this
      · have := g (-P₀) (by rw [abs_neg,abs_of_nonneg hP])
        simp only [d]; rw [h]
        rw [h] at this
        rwa [neg_mul,← mul_neg] at this
    have hk : |(k:ℝ)| * w₀ ≤ d+(1+D)*w₀ := by
      have h₁ : |(q.start:ℝ)-z| ≤ d+D*w₀ := by
        have e : D*K*S.B r^2 = D*w₀ := by simp only [w₀]; ring
        rw [e] at he
        rcases he with h | h
        · linarith only [h,abs_nonneg (q.displacement:ℝ)]
        · have e₁ : (q.start:ℝ)-z = (q.finish-z)-q.displacement := by
            simp only [History.displacement]; push_cast; ring
          rw [e₁]
          exact (abs_sub _ _).trans (by linarith only [h])
      have h₂ : |(k:ℝ)*w₀| ≤ |(q.start:ℝ)-z|+w₀ := by
        have e₂ : (k:ℝ)*w₀ = (q.start-z)-((q.start-z)-k*w₀) := by ring
        rw [e₂]
        refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
        rw [abs_le]
        constructor <;> [linarith only [k₁,hw₀]; linarith only [k₂]]
      rw [abs_mul,abs_of_pos hw₀] at h₂
      linarith only [h₁,h₂]
    have hk' : |(k:ℝ)| * K ≤ d/S.B r^2+(1+D)*K := by
      have e : d/S.B r^2+(1+D)*K = (d+(1+D)*w₀)/S.B r^2 := by
        simp only [w₀]; field_simp
      rw [e,le_div_iff₀ hW]
      calc _ = |(k:ℝ)| * w₀ := by simp only [w₀]; ring
        _ ≤ _ := hk
    have hc : C*(K+(y+1/C*|(k:ℝ)| * K)) = C*(K+y)+|(k:ℝ)| * K := by field_simp; ring
    rw [hc] at g'
    have h₃ : P₀*d/S.B r^2-(C+2+D)*(K+y) ≤ q.cost (v 0)/S.B r := by
      have := mul_nonneg (by positivity : 0 ≤ 1+D) hy
      linarith only [g',hk',this,hK₀,hy]
    have h₄ := mul_le_mul_of_nonneg_right h₃ hB.le
    have e₁ : P₀*d/S.B r^2*S.B r = P₀*d/S.B r := by field_simp
    rw [sub_mul,e₁,div_mul_cancel₀ _ hB.ne'] at h₄
    have h₅ : (C+2+D)*(K+y)*S.B r ≤ max (C*A) (C+2+D)*(K+y)*S.B r := by
      gcongr
      exact le_max_right _ _
    change P₀*d/S.B r-_ ≤ _
    linarith only [h₄,h₅]
  calc _ ≤ (P.prod P).real (⋃ k, E k) := measureReal_mono incl (measure_ne_top _ _)
    _ ≤ ∑' k : ℤ, C*Real.exp (-(y+1/C*|(k:ℝ)| * K)) := by
        refine ENNReal.toReal_le_of_le_ofReal
          (tsum_nonneg fun _ => by positivity) ?_
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs₃]
        refine (measure_iUnion_le _).trans (tsum_le_tsum fun k => ?_)
        rw [← ENNReal.ofReal_toReal (measure_ne_top (P.prod P) (E k))]
        exact ENNReal.ofReal_le_ofReal (hE k)
    _ = C*∑' k : ℤ, Real.exp (-(y+1/C*|(k:ℝ)| * K)) := tsum_mul_left
    _ ≤ C*(A*Real.exp (-y)) := mul_le_mul_of_nonneg_left hs₂ hC.le
    _ = C*A*Real.exp (-y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

end TetrominoDeposition.Shells.Costs
