/-
Le Chen. The hypothesis finish of the panel step for the changed clocks, and the upper
half between two rounded sites. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Finish
public import TetrominoDeposition.Shells.Lines.Descend

@[expose] public section
noncomputable section

open Filter Set

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Interior (CostComparison exitError)

variable {S : Scales} {v : ℝ → ℝ} {F : Shape} {B₀ : ℝ}

/-- From an added launch w to a site j at the end of the panel that starts at the time t.
The launch comes at least s/8+1 before this end. -/
theorem finish_new (hS : S.Physical v) (hF : F.Valid S v B₀) {D C u ε : ℝ} {k : ℕ}
    (hD : 0 < D) (hu : 1 ≤ u) (hC : 1 ≤ C) (hk : 1 ≤ k) (hε : ε ∈ Ioo (0:ℝ) (1/4))
    (cut : ∀ X, RegularAxis X → Cutting X) :
    ∃ L ρ : ℝ, L = stepCost S F D C u (v 0) k ∧ ρ = stepRange S F D C u k ∧ 0 < L ∧ 0 < ρ ∧
      ∀ᶠ s : ℝ in atTop, ∀ (t y : ℝ) (X Y : AxisZ)
      (N : Set (ℝ × Tag)), RegularAxis X → More X Y N →
      (∀ q ∈ N, ∀ z, ¬ Launch X q.1 z) → CostComparison S (v 0) F ε C k t s y u X →
      ∀ w : ℝ × Tag, t ≤ w.1 → w.1+1+s/8 ≤ t+s → ∀ (J : Set ℤ) (i j : ℤ),
        |(i:ℝ)-y| ≤ D*S.W s → |(j:ℝ)-y| ≤ D*S.W s → siteWindow i (ρ*S.W s) ⊆ J →
          ∃ r : History, r.Across Y none (after w.1) (before (t+s)) ∧ r.Confined none J ∧
            r.start = i ∧ r.finish = j ∧ r.cost (v 0) ≤ L*S.B s := by
  obtain ⟨A,ρ,eA,eρ,hA,hρ,hl⟩ := old_link hS hF hD hu hC hk hε
  refine ⟨|v 0|+2*A+1,ρ,by rw [eA]; rfl,eρ,by positivity,hρ,?_⟩
  filter_upwards [hl,Selected.Rally.grows hS,eventually_ge_atTop S.t₀] with s h hB hs₀
  intro t y X Y N hX hM hq hc w h₁ h₂ J i j hi hj hJ
  have hs := hS.t₀_pos.trans_le hs₀
  have hW := hS.W_pos hs
  have hold := h t y X (cut X hX) hc (w.1+1) (t+s-(w.1+1)) (by linarith) (by linarith)
    (by linarith) i j hi hj
  have hnew := hM.links cut hX hq hold
  have hi' : i ∈ siteWindow (i:ℝ) (ρ*S.W s) := by
    change |(i:ℝ)-i| ≤ _
    rw [sub_self,abs_zero]
    positivity
  obtain ⟨r,hr,hr₁,hr₂,hr₃,hr₄⟩ := stay_link hM.regular (cut Y hM.regular) zero_lt_one hi' hnew
  rw [show w.1+1+(t+s-(w.1+1)) = t+s by ring] at hr
  refine ⟨r,hr,fun c hc' => hJ (hr₁ c hc'),hr₂,hr₃,hr₄.trans ?_⟩
  have : v 0*1 ≤ |v 0| * S.B s := by
    rw [mul_one]
    exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hB)
  have : 0 ≤ A*S.B s := mul_nonneg hA.le (zero_le_one.trans hB)
  linarith

/-- The upper half between least costs. A return of the changed clocks saves H b(s) at the
site i, in the middle part of the panel. -/
theorem up_new (hS : S.Physical v) (hF : F.Valid S v B₀) {D C u ε : ℝ} {k : ℕ}
    (hD : 0 < D) (hu : 1 ≤ u) (hC : 1 ≤ C) (hk : 1 ≤ k) (hε : ε ∈ Ioo (0:ℝ) (1/4))
    (cut : ∀ X, RegularAxis X → Cutting X) :
    ∃ L ρ : ℝ, L = stepCost S F D C u (v 0) k ∧ ρ = stepRange S F D C u k ∧ 0 < L ∧ 0 < ρ ∧
      ∀ᶠ s : ℝ in atTop, ∀ (a c H w : ℝ) (X Y : AxisZ)
      (N : Set (ℝ × Tag)) (J : ℕ → Set ℤ) (x₀ : ℤ) (n : ℕ) (y y' i r r' : ℤ),
      RegularAxis X → More X Y N → (∀ q ∈ N, ∀ z, ¬ Launch X q.1 z) →
      CostComparison S (v 0) F ε C k (a+n*s) s c u X →
      |(y:ℝ)-c| ≤ D*S.W s → |(y':ℝ)-c| ≤ D*S.W s → |(i:ℝ)-c| ≤ D*S.W s →
      siteWindow y (ρ*S.W s) ⊆ J n → siteWindow i (ρ*S.W s) ⊆ J n → siteWindow i w ⊆ J n →
      Return (v 0) (a+n*s+3*s/8) (s/4) w (H*S.B s) i Y →
      Best a s (v 0) J x₀ n y r Y → Best a s (v 0) J x₀ (n+1) y' r' Y →
        v 0*((n+1:ℕ)*s)-r' ≤ v 0*(n*s)-r-(H-L)*S.B s := by
  obtain ⟨A,ρ,eA,eρ,hA,hρ,hl⟩ := old_link hS hF hD hu hC hk hε
  refine ⟨|v 0|+2*A+1,ρ,by rw [eA]; rfl,eρ,by positivity,hρ,?_⟩
  filter_upwards [hl,Selected.Rally.grows hS,eventually_ge_atTop S.t₀] with s h hB hs₀
  intro a c H w X Y N J x₀ n y y' i r r' hX hM hq hc hy hy' hi hJ hJ' hw hg hb hb'
  have hs := hS.t₀_pos.trans_le hs₀
  have mono {t h r : ℝ} {I I' W W' : Set ℤ} (hWW : W ⊆ W')
      (hh : GainLinks.Links t h (v 0) r I I' W Y) : GainLinks.Links t h (v 0) r I I' W' Y := by
    intro x hx z hz
    obtain ⟨p,⟨hp,hj⟩,hp'⟩ := hh x hx z hz
    exact ⟨p,⟨hp,fun d hd => hWW (hj d hd)⟩,hp'⟩
  have h₁ := mono hJ (hM.links cut hX hq (h (a+n*s) c X (cut X hX) hc (a+n*s) (3*s/8) le_rfl
    (by linarith) (by linarith) y i hy hi))
  have h₂ := mono hJ' (hM.links cut hX hq (h (a+n*s) c X (cut X hX) hc (a+n*s+3*s/8+s/4) (3*s/8)
    (by linarith) (by linarith) (by linarith) i y' hi hy'))
  have h₃ := Best.up (cut Y hM.regular) hb hb' (by ring) h₁ hg hw h₂
  have : 0 ≤ |v 0| * S.B s := mul_nonneg (abs_nonneg _) (zero_le_one.trans hB)
  linarith

end TetrominoDeposition.Shells.Lines
