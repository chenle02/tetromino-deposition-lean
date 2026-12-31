/-
Le Chen. The least costs in one tube follow their targets, for the changed clocks. The
cost of a part between two added launches of a panel is read after the single change of this
panel, as the tube does not see the other changes. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Close

@[expose] public section
noncomputable section

open Filter Set

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open Diameter (splice_before_lt_after)
open Variables (Scales Shape)
open Interior (CostComparison exitError)

variable {S : Scales} {v : ℝ → ℝ} {F : Shape} {B₀ : ℝ}

/-- Z has the launches of Y that the tube sees in this panel, and it satisfies the cost
estimates there. -/
theorem new_floor (hS : S.Physical v) (hF : F.Valid S v B₀) :
    ∀ᶠ s : ℝ in atTop, ∀ (ε C D u t y : ℝ) (k : ℕ) (Y Z : AxisZ) (J : Set ℤ) (b d : ℝ)
      (o : History), ε ∈ Ioo (0:ℝ) (1/4) → 1 ≤ C → 1 ≤ k → 0 < D → 1 ≤ u →
      CostComparison S (v 0) F ε C k t s y u Z →
      (∀ r ∈ Icc t (t+s), ∀ z : Tag, z.1 ∈ J → (Launch Y r z ↔ Launch Z r z)) →
      t ≤ b → d ≤ t+s → o.Across Y none (before b) (after d) → o.Confined none J →
      |(o.start:ℝ)-y| ≤ D*S.W s →
        -((exitError S D C u k+3)*S.B s) ≤ o.cost (v 0) := by
  filter_upwards [part_floor hS hF] with s h
  intro ε C D u t y k Y Z J b d o hε hC hk hD hu hc he hb hd ho hj hy
  have hz := Interior.cyl_persist ho hj fun r hr z hz => he r ⟨hb.trans hr.1,hr.2.trans hd⟩ z hz
  exact h ε C D u t y k Z o hε hC hk hD hu hc hz.1 (by rw [hz.2.1]; exact hb)
    (by rw [hz.2.2]; exact hd) (min_le_iff.mpr (.inl hy))

/-- E:tt-track. D is the size of the boxes and D' that of the tube, in units of W_s. -/
theorem tuned (hS : S.Physical v) (hF : F.Valid S v B₀) {D C u ε : ℝ} {κ : ℕ}
    (hD : 0 < D) (hu : 1 ≤ u) (hC : 1 ≤ C) (hκ : 1 ≤ κ) (hε : ε ∈ Ioo (0:ℝ) (1/4))
    (cut : ∀ X, RegularAxis X → Cutting X) :
    ∃ L ρ : ℝ, L = stepCost S F D C u (v 0) κ ∧ ρ = stepRange S F D C u κ ∧ 0 < L ∧ 0 < ρ ∧
      ∀ᶠ s : ℝ in atTop,
      ∀ (a D' A u₁ u₂ H₁ H₂ R₁ R₂ w : ℝ) (K : ℕ) (X Y : AxisZ) (N : Set (ℝ × Tag))
        (Z : ℕ → AxisZ) (J : ℕ → Set ℤ) (z : ℕ → ℝ) (y k i : ℕ → ℤ) (e : ℕ → Bool)
        (T : ℕ → ℝ),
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
      T 0 = 0 → (∀ j < K, 3*R₁*S.B s ≤ T j-T (j+1) ∧ T j-T (j+1) ≤ 5*R₁*S.B s) →
      (∀ j ≤ K, Best a s (v 0) J (y 0) j (y j) (k j) Y) →
      (∀ j < K, (e j = true ↔ Reach a s (v 0) J (y 0) j (y j) ⌈v 0*(j*s)-T j⌉ Y)) →
        ∀ j ≤ K, |v 0*(j*s)-k j-T j| ≤ 3*R₂*S.B s := by
  obtain ⟨L₁,ρ₁,eL₁,eρ₁,hL₁,hρ₁,hf⟩ := finish_new hS hF hD hu hC hκ hε cut
  obtain ⟨L₂,ρ₂,eL₂,eρ₂,hL₂,hρ₂,hg⟩ := up_new hS hF hD hu hC hκ hε cut
  refine ⟨max L₁ L₂,max ρ₁ ρ₂,by rw [eL₁,eL₂,max_self],by rw [eρ₁,eρ₂,max_self],by positivity,by positivity,?_⟩
  filter_upwards [hf,hg,old_parts hS hF,new_floor hS hF,eventually_ge_atTop S.t₀]
    with s hf hg ho hn hs₀
  intro a D' A u₁ u₂ H₁ H₂ R₁ R₂ w K X Y N Z J z y k i e T hX hM hq hc hc' hD' hJ hJ' hy hN
    hr hu₁ hu₂ hZ hA hR₁ hR₂ hR hH₁ hH hH₂ hL hA₀ hT₀ hT best lev
  have hs := hS.t₀_pos.trans_le hs₀
  have hb := hS.pos s hs
  have hW := hS.W_pos hs
  have hY := cut Y hM.regular
  set L := max L₁ L₂ with hLdef
  have hL₀ : 0 < L := by positivity
  have wide {ρ' : ℝ} (h : ρ' ≤ max ρ₁ ρ₂) (j : ℤ) :
      siteWindow (j:ℝ) (ρ'*S.W s) ⊆ siteWindow j (max ρ₁ ρ₂*S.W s) :=
    fun x hx => le_trans hx (mul_le_mul_of_nonneg_right h hW.le)
  have hR₀ : 0 ≤ R₁ := by linarith
  have hCL : 2*A/L*L = 2*A := div_mul_cancel₀ _ hL₀.ne'
  refine greedy (G₁ := H₁-L) (G₂ := H₂-L) (L := L) (C := 2*A/L) hb.le (by positivity) hL₀.le
    hR₀ hR (by rw [hCL]; linarith) (by linarith) (by linarith)
    (by rw [add_mul,mul_assoc,hCL]; linarith) rfl hT₀ hT best lev (fun n hn' => ?_)
    (fun n hn' => ?_)
  · -- the upper half
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hy n hn'
    have h := hg a (z n) _ w X Y N J (y 0) n (y n) (y (n+1)) (i n) (k n) (k (n+1)) hX hM hq
      (hc n hn') h₁ h₂ h₃ ((wide (le_max_right _ _) _).trans (hJ' n hn' _ h₁))
      ((wide (le_max_right _ _) _).trans (hJ' n hn' _ h₃)) h₄ (hr n hn')
      (best n hn'.le) (best (n+1) hn')
    refine h.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right ?_ hb.le) _)
    have := le_max_right L₁ L₂
    split_ifs <;> linarith
  · -- the lower half
    have hold := ho ε C D' u a A κ n X z J hε hC hκ hD' hu
      (fun j hj => hJ j (hj.trans_lt hn')) hA (fun m j i h₁ h₂ => hc' m j i (by omega) (by omega))
    refine Best.down hY hM hs hb.le (by positivity) hL₀.le ?_ rfl
      (fun m hm => best m (hm.trans hn')) (fun m hm q hq' h₁ h₂ j hj hd => ?_)
      (fun m hm c d hc₁ hd₁ h₁ h₂ h₃ o ho' hs' => ?_)
      (fun q hq' q' _ h₁ h₂ h₃ o ho' hj hst _ => ?_)
    · split_ifs <;> linarith
    · have hmK := hm.trans hn'
      obtain ⟨h₃,h₄⟩ := hN m hmK q hq' h₁ h₂ j hj hd
      obtain ⟨r,hr₁,hr₂,hr₃,hr₄,hr₅⟩ := hf (a+m*s) (z m) X Y N hX hM hq (hc m hmK) q h₁ h₄
        (J m) j (y (m+1)) h₃ (hy m hmK).2.1
        ((wide (le_max_left _ _) _).trans (hJ' m hmK _ h₃))
      exact ⟨r,hr₁,hr₂,hr₃,hr₄,hr₅.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hb.le)⟩
    · have h := hold m hm c d hc₁ hd₁ h₁ h₂ h₃ o ho' hs'
      rw [hCL]
      linarith
    · have hos : o.start ∈ J n := by
        have h₄ := hj o.first ⟨ho'.1.1,le_rfl,ho'.1.2.2.1⟩
        exact (Diameter.splice_start hY ho'.1) ▸ h₄
      have hnear := (hN n hn' q hq' h₁ (h₂.trans_lt h₃) o.start hos (by rw [hst]; simp)).1
      obtain ⟨hZ₁,hZ₂⟩ := hZ n hn'
      have hue : 1 ≤ if e n then u₁ else u₂ := by split_ifs <;> assumption
      have h := hn ε C D _ _ (z n) κ Y (Z n) (J n) q.1 q'.1 o hε hC hκ hD hue hZ₁ hZ₂ h₁ h₃.le
        ho' hj hnear
      refine le_trans (neg_le_neg (mul_le_mul_of_nonneg_right ?_ hb.le)) h
      split_ifs <;> assumption

end TetrominoDeposition.Shells.Lines
