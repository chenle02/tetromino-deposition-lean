/-
Le Chen. E:tt-track with the target of a line. The least costs exist, and each is near
the target of its panel. The number W is the offset ω b(r) of the line. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Attained
public import TetrominoDeposition.Shells.Lines.Grouped

@[expose] public section
noncomputable section

open Filter Set

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Interior (CostComparison exitError)

variable {S : Scales} {v : ℝ → ℝ} {F : Shape} {B₀ : ℝ}

/-- One step of the target, for an offset that is small against the whole saving. -/
theorem target_step {R b W : ℝ} {K : ℕ} (hK : 0 < K) (hW : |W| ≤ R*b*K) (j : ℕ) :
    3*R*b ≤ target (4*R*b) W K j-target (4*R*b) W K (j+1) ∧
      target (4*R*b) W K j-target (4*R*b) W K (j+1) ≤ 5*R*b := by
  have hk : (0:ℝ) < K := Nat.cast_pos.mpr hK
  have h₁ : |W/K| ≤ R*b := by rwa [abs_div,abs_of_pos hk,div_le_iff₀ hk]
  have h₂ : target (4*R*b) W K j-target (4*R*b) W K (j+1) = 4*R*b-W/K := by
    unfold target; push_cast; ring
  rw [h₂]
  have := abs_le.mp h₁
  constructor <;> linarith

/-- D is the size of the boxes and D' that of the tube, in units of W_s. -/
theorem tracked_target (hS : S.Physical v) (hF : F.Valid S v B₀) {D C u ε : ℝ} {κ : ℕ}
    (hD : 0 < D) (hu : 1 ≤ u) (hC : 1 ≤ C) (hκ : 1 ≤ κ) (hε : ε ∈ Ioo (0:ℝ) (1/4))
    (cut : ∀ X, RegularAxis X → Cutting X) :
    ∃ L ρ : ℝ, L = stepCost S F D C u (v 0) κ ∧ ρ = stepRange S F D C u κ ∧ 0 < L ∧ 0 < ρ ∧
      ∀ᶠ s : ℝ in atTop,
      ∀ (a D' A u₁ u₂ H₁ H₂ R₁ R₂ w : ℝ) (K : ℕ) (X Y : AxisZ) (N : Set (ℝ × Tag))
        (Z : ℕ → AxisZ) (J : ℕ → Set ℤ) (z : ℕ → ℝ) (y i : ℕ → ℤ) (e : ℕ → Bool)
        (W : ℝ),
      RegularAxis X → More X Y N → (∀ q ∈ N, ∀ t, ¬ Launch X q.1 t) →
      -- the old cost estimates, for one panel and for all slabs of panels in the strip
      (∀ n < K, CostComparison S (v 0) F ε C κ (a+n*s) s (z n) u X) →
      (∀ m j i : ℕ, m+j < K → i < K →
        CostComparison S (v 0) F ε C κ (a+m*s) (((j:ℝ)+1)*s) (z i) u X) →
      -- the tube, the rounded sites and the boxes
      0 < D' → (∀ n < K, J n ⊆ siteWindow (z n) (D'*S.W s)) →
      (∀ n < K, ∀ j : ℤ, |(j:ℝ)-z n| ≤ D*S.W s → siteWindow j (ρ*S.W s) ⊆ J n) →
      (∀ n < K, |(y n:ℝ)-z n| ≤ D*S.W s ∧ |(y (n+1):ℝ)-z n| ≤ D*S.W s ∧
        |(i n:ℝ)-z n| ≤ D*S.W s ∧ siteWindow (i n) w ⊆ J n) →
      (∀ n < K, ∀ q ∈ N, a+n*s ≤ q.1 → q.1 < a+n*s+s → ∀ j ∈ J n, |(j:ℝ)-q.2.1| ≤ 1 →
        |(j:ℝ)-z n| ≤ D*S.W s ∧ q.1+1+s/8 ≤ a+n*s+s) →
      -- the return and the cost estimates after the change of one panel
      (∀ n < K, Return (v 0) (a+n*s+3*s/8) (s/4) w ((if e n then H₁ else H₂)*S.B s) (i n) Y) →
      1 ≤ u₁ → 1 ≤ u₂ →
      (∀ n < K, CostComparison S (v 0) F ε C κ (a+n*s) s (z n) (if e n then u₁ else u₂) (Z n) ∧
        ∀ r ∈ Icc (a+n*s) (a+n*s+s), ∀ t : Tag, t.1 ∈ J n →
          (Launch Y r t ↔ Launch (Z n) r t)) →
      -- the constants
      exitError S D' C u κ+3 ≤ A → exitError S D C u₁ κ+3 ≤ R₁ →
      exitError S D C u₂ κ+3 ≤ R₂ → 20*R₁ ≤ R₂ → 2*A+L ≤ H₁ → H₁ ≤ H₂ → 10*R₁+L ≤ H₂ →
      L+4*A ≤ R₁ → 0 ≤ A →
      -- the targets and the test
      0 < K → (∀ n < K, (J n).Finite) → |W| ≤ R₁*S.B s*K →
      (∀ j < K, (e j = true ↔ Reach a s (v 0) J (y 0) j (y j) ⌈v 0*(j*s)-target (4*R₁*S.B s) W K j⌉ Y)) →
        ∃ k : ℕ → ℤ, (∀ j ≤ K, Best a s (v 0) J (y 0) j (y j) (k j) Y) ∧
          ∀ j ≤ K, |v 0*(j*s)-k j-target (4*R₁*S.B s) W K j| ≤ 3*R₂*S.B s := by
  obtain ⟨L₁,ρ₁,eL,eρ,hL,hρ,ht⟩ := tuned hS hF hD hu hC hκ hε cut
  obtain ⟨A₀,ρ₂,-,eρ₂,hA₀,-,hl⟩ := old_link hS hF hD hu hC hκ hε
  refine ⟨L₁,ρ₁,eL,eρ,hL,hρ,?_⟩
  filter_upwards [ht,hl,eventually_ge_atTop S.t₀] with s ht hl hs₀
  intro a D' A u₁ u₂ H₁ H₂ R₁ R₂ w K X Y N Z J z y i e W hX hM hq hc hc' hD' hJ hJ' hy hN hr hu₁
    hu₂ hZ hA hR₁ hR₂ hR hH₁ hH hH₂ hL' hA' hK hfin hW lev
  have hs := hS.t₀_pos.trans_le hs₀
  obtain ⟨k,hk⟩ := best_all (v := v 0) hM.regular (cut Y hM.regular) hs hfin (y := y)
    fun m hm => ⟨A₀*S.B s,by
      obtain ⟨h₁,h₂,-,-⟩ := hy m hm
      have h₃ := hM.links cut hX hq (hl (a+m*s) (z m) X (cut X hX) (hc m hm) (a+m*s) s le_rfl
        le_rfl (by linarith) (y m) (y (m+1)) h₁ h₂)
      intro x hx x' hx'
      obtain ⟨p,⟨hp,hj⟩,hp'⟩ := h₃ x hx x' hx'
      exact ⟨p,⟨hp,fun c hc => hJ' m hm _ h₁ (by rw [eρ,← eρ₂]; exact hj c hc)⟩,hp'⟩⟩
  exact ⟨k,hk,ht a D' A u₁ u₂ H₁ H₂ R₁ R₂ w K X Y N Z J z y k i e _ hX hM hq hc hc' hD' hJ hJ' hy hN
    hr hu₁ hu₂ hZ hA hR₁ hR₂ hR hH₁ hH hH₂ hL' hA' (by simp [target])
    (fun j _ => target_step hK hW j) hk lev⟩

end TetrominoDeposition.Shells.Lines
