/-
Le Chen. The cost of a group in one tube for the changed clocks. It is the hypothesis
group of the joined theorem. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Tuned
public import TetrominoDeposition.Shells.Lines.Low
public import TetrominoDeposition.Shells.Lines.Boxes

@[expose] public section
noncomputable section

open Filter Set

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open Diameter (splice_before_lt_after)
open Variables (Scales Shape)
open Interior (CostComparison exitError)

variable {S : Scales} {v : ℝ → ℝ} {F : Shape} {B₀ : ℝ}

/-- For every path and every two of its used launches. A launch in the panel n that the
path meets in the tube comes in the middle part of the panel and lies in the box. -/
theorem grouped (hS : S.Physical v) (hF : F.Valid S v B₀) {D C u ε : ℝ} {κ : ℕ}
    (hD : 0 < D) (hu : 1 ≤ u) (hC : 1 ≤ C) (hκ : 1 ≤ κ) (hε : ε ∈ Ioo (0:ℝ) (1/4))
    (cut : ∀ X, RegularAxis X → Cutting X) :
    ∃ L ρ : ℝ, L = stepCost S F D C u (v 0) κ ∧ ρ = stepRange S F D C u κ ∧ 0 < L ∧ 0 < ρ ∧
      ∀ᶠ s : ℝ in atTop,
      ∀ (a E σ w : ℝ) (K : ℕ) (X Y : AxisZ) (N : Set (ℝ × Tag)) (J : ℕ → Set ℤ) (z : ℕ → ℝ)
        (y k : ℕ → ℤ),
      RegularAxis X → More X Y N → (∀ q ∈ N, ∀ t, ¬ Launch X q.1 t) →
      (∀ n < K, CostComparison S (v 0) F ε C κ (a+n*s) s (z n) u X) →
      (∀ n < K, ∀ j : ℤ, |(j:ℝ)-z n| ≤ D*S.W s → siteWindow j (ρ*S.W s) ⊆ J n) →
      (∀ n < K, |(y n:ℝ)-z n| ≤ D*S.W s ∧ |(y (n+1):ℝ)-z n| ≤ D*S.W s) →
      (∀ n < K, ∀ q ∈ N, a+n*s ≤ q.1 → q.1 < a+n*s+s → ∀ j ∈ J n, |(j:ℝ)-q.2.1| ≤ 1 →
        |(j:ℝ)-z n| ≤ D*S.W s ∧ a+n*s+s/8 ≤ q.1 ∧ q.1+1+s/8 ≤ a+n*s+s) →
      (∀ j ≤ K, Best a s (v 0) J (y 0) j (y j) (k j) Y) →
      (∀ j ≤ K, |v 0*(j*s)-k j-target σ w K j| ≤ E) →
      ∀ (p : History) (n : ℕ) (q : ℕ → ℝ × Tag) (m : ℕ → ℕ), Listed N p n q → p.Valid Y none →
        (∀ i ≤ n, m i < K ∧ a+m i*s ≤ (q i).1 ∧ (q i).1 < a+m i*s+s) →
        ∀ i j, i ≤ j → j ≤ n → Inside a s J K p (before (q i).1) (after (q j).1) →
          (-σ+w/K)*((m j:ℝ)-m i+1)-(2*E+2*(L*S.B s)) ≤
            (p.restrict (before (q i).1) (after (q j).1)).cost (v 0) := by
  obtain ⟨L₁,ρ₁,eL₁,eρ₁,hL₁,hρ₁,hf⟩ := finish_new hS hF hD hu hC hκ hε cut
  obtain ⟨L₂,ρ₂,eL₂,eρ₂,hL₂,hρ₂,hg⟩ := old_link hS hF hD hu hC hκ hε
  have hle : L₂ ≤ L₁ := by
    rw [eL₁,stepCost,← eL₂]
    linarith [abs_nonneg (v 0)]
  refine ⟨max L₁ L₂,max ρ₁ ρ₂,by rw [max_eq_left hle,eL₁],by rw [eρ₁,eρ₂,max_self],by positivity,by positivity,?_⟩
  filter_upwards [hf,hg,eventually_ge_atTop S.t₀] with s hf hg hs₀
  intro a E σ w K X Y N J z y k hX hM hq hc hJ hy hN best near p n q m hl hp hm i j hij hj ho
  have hs := hS.t₀_pos.trans_le hs₀
  have hb := hS.pos s hs
  have hW := hS.W_pos hs
  have hY := cut Y hM.regular
  have wide {ρ' : ℝ} (h : ρ' ≤ max ρ₁ ρ₂) (j : ℤ) :
      siteWindow (j:ℝ) (ρ'*S.W s) ⊆ siteWindow j (max ρ₁ ρ₂*S.W s) :=
    fun x hx => le_trans hx (mul_le_mul_of_nonneg_right h hW.le)
  have self (x : ℤ) : x ∈ siteWindow (x:ℝ) (max ρ₁ ρ₂*S.W s) := by
    change |(x:ℝ)-x| ≤ _
    rw [sub_self,abs_zero]
    positivity
  have hi := hij.trans hj
  have hqq := hl.le hij hj
  have hle : before (q i).1 ≤ after (q j).1 :=
    (Interior.cyl_before hqq).trans (splice_before_lt_after _).le
  have hyJ (l : ℕ) (h : l < K) : y l ∈ J l ∧ y (l+1) ∈ J l :=
    ⟨hJ l h _ (hy l h).1 (self _),hJ l h _ (hy l h).2 (self _)⟩
  obtain ⟨hi₁,hi₂,hi₃⟩ := hm i hi
  obtain ⟨hj₁,hj₂,hj₃⟩ := hm j hj
  have hti := hl.hit i hi
  have htj := hl.hit j hj
  refine group_target hl hY hp hs best near hyJ hm hij hj ho ?_ ?_
  · -- from the rounded site to the first launch
    have hin := ho _ (.inl rfl) le_rfl hle (m i) hi₁ (Interior.cyl_before hi₂)
      (Interior.cyl_before hi₃.le)
    obtain ⟨h₁,h₂,-⟩ := hN _ hi₁ _ hti.1 hi₂ hi₃ _ hin
      (hti.site_near hY hp (.inl rfl) le_rfl (splice_before_lt_after _).le)
    have h₃ := hM.links cut hX hq (hg (a+m i*s) (z (m i)) X (cut X hX) (hc _ hi₁) (a+m i*s)
      ((q i).1-(a+m i*s)) le_rfl (by linarith) (by linarith) _ _ (hy _ hi₁).1 h₁)
    obtain ⟨r,⟨hr,hr'⟩,hr₁,hr₂,hr₃⟩ := h₃ _ rfl _ rfl
    rw [add_sub_cancel] at hr
    exact ⟨r,hr,fun b hb' => hJ _ hi₁ _ (hy _ hi₁).1 (wide (le_max_right _ _) _ (hr' b hb')),
      hr₁,hr₂,hr₃.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hb.le)⟩
  · -- from the last launch to the next rounded site
    have hin := ho _ (.inr (.inl rfl)) hle le_rfl (m j) hj₁
      ((Interior.cyl_before hj₂).trans (splice_before_lt_after _).le) (after_le_before hj₃)
    obtain ⟨h₁,-,h₂⟩ := hN _ hj₁ _ htj.1 hj₂ hj₃ _ hin
      (htj.site_near hY hp (.inr (.inl rfl)) (splice_before_lt_after _).le le_rfl)
    obtain ⟨r,hr₁,hr₂,hr₃,hr₄,hr₅⟩ := hf (a+m j*s) (z (m j)) X Y N hX hM hq (hc _ hj₁) (q j)
      hj₂ h₂ (J (m j)) _ (y (m j+1)) h₁ (hy _ hj₁).2
      ((wide (le_max_left _ _) _).trans (hJ _ hj₁ _ h₁))
    exact ⟨r,hr₁,hr₂,hr₃,hr₄,hr₅.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hb.le)⟩

end TetrominoDeposition.Shells.Lines
