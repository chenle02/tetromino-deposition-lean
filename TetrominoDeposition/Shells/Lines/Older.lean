/-
Le Chen. An old part from one of the last panels costs at least a square root of the
number of panels. It is the hypothesis old of the panel step. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Outer
public import TetrominoDeposition.Shells.Lines.Step

@[expose] public section
noncomputable section

open Filter Set

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ)
open Diameter (splice_before_lt_after)
open Variables (Scales Shape)
open Interior (CostComparison exitError exit_error_pos)

variable {S : Scales} {v : ℝ → ℝ} {F : Shape} {B₀ : ℝ}

/-- Each layer from a to the end of the panel n lies in a panel k ≤ n. -/
theorem layer_panel {a s : ℝ} (hs : 0 < s) {n : ℕ} {c : Layer} (hc : IsLayer none c)
    (h₀ : before a ≤ c) (h₁ : c ≤ before (a+n*s+s)) :
    ∃ k ≤ n, before (a+k*s) ≤ c ∧ c ≤ before (a+k*s+s) := by
  have t₀ : a ≤ time c := Interior.time_mono h₀
  have t₁ : time c ≤ a+n*s+s := Interior.time_mono h₁
  have up {u : ℝ} (h : u ≤ time c) : before u ≤ c := by
    rcases hc with hc | hc | hc
    · rw [hc]; exact Interior.cyl_before h
    · rw [hc]; exact (Interior.cyl_before h).trans (splice_before_lt_after _).le
    · exact (hc.1 rfl).elim
  have down {u : ℝ} (h : time c < u) : c ≤ before u := by
    rcases hc with hc | hc | hc
    · rw [hc]; exact Interior.cyl_before h.le
    · rw [hc]; exact after_le_before h
    · exact (hc.1 rfl).elim
  rcases t₁.lt_or_eq with h | h
  · obtain ⟨k,hk,h₂,h₃⟩ := panel_of (n := n+1) hs t₀ (by push_cast; linarith)
    exact ⟨k,Nat.lt_succ_iff.mp hk,up h₂,down h₃⟩
  · exact ⟨n,le_rfl,up (by linarith),h₁⟩

/-- On the event of the cost estimates over j+1 panels. -/
theorem old_floor (hS : S.Physical v) (hF : F.Valid S v B₀) :
    ∀ᶠ s : ℝ in atTop, ∀ (ε C D u a y : ℝ) (k j : ℕ) (X : AxisZ) (o : History),
      ε ∈ Ioo (0:ℝ) (1/4) → 1 ≤ C → 1 ≤ k → 0 < D → 1 ≤ u →
      CostComparison S (v 0) F ε C k a (((j:ℝ)+1)*s) y u X → o.Valid X none →
      a ≤ time o.first → time o.last ≤ a+((j:ℝ)+1)*s → |(o.start:ℝ)-y| ≤ D*S.W s →
        -((exitError S D C u k+3)*Real.sqrt ((j:ℝ)+1)*S.B s) ≤ o.cost (v 0) := by
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp (part_floor hS hF)
  filter_upwards [eventually_ge_atTop T₀,eventually_ge_atTop S.t₀] with s hs hs₀
  intro ε C D u a y k j X o hε hC hk hD hu hc ho h₁ h₂ hy
  have hs₁ := hS.t₀_pos.trans_le hs₀
  have hj : (0:ℝ) ≤ j := j.cast_nonneg
  have hle : s ≤ ((j:ℝ)+1)*s := le_mul_of_one_le_left hs₁.le (by linarith)
  have hB := hS.pos s hs₁
  have hE : 0 < exitError S D C u k := exit_error_pos hS hD hu hC
  have hr := (hS.ratios _ _ hs₀ hle).2.2
  rw [mul_div_cancel_right₀ _ hs₁.ne',div_le_iff₀ hB] at hr
  have h := hT₀ _ (hs.trans hle) ε C D u a y k X o hε hC hk hD hu hc ho h₁ h₂
    (min_le_iff.mpr (.inl (hy.trans (mul_le_mul_of_nonneg_left (hS.W_mono hs₁ hle) hD.le))))
  have h₃ := mul_le_mul_of_nonneg_left hr (show 0 ≤ exitError S D C u k+3 by linarith)
  linarith

/-- The hypothesis old of the panel step, from the cost estimates for the slabs of panels
about the centres z of the tube. All slabs start at a or later. -/
theorem old_parts (hS : S.Physical v) (hF : F.Valid S v B₀) :
    ∀ᶠ s : ℝ in atTop, ∀ (ε C D u a A : ℝ) (k n : ℕ) (X : AxisZ) (z : ℕ → ℝ)
      (J : ℕ → Set ℤ),
      ε ∈ Ioo (0:ℝ) (1/4) → 1 ≤ C → 1 ≤ k → 0 < D → 1 ≤ u →
      (∀ i ≤ n, J i ⊆ siteWindow (z i) (D*S.W s)) → exitError S D C u k+3 ≤ A →
      (∀ m j i : ℕ, m+j ≤ n → i ≤ n →
        CostComparison S (v 0) F ε C k (a+m*s) (((j:ℝ)+1)*s) (z i) u X) →
      ∀ m ≤ n, ∀ c d, IsLayer none c → IsLayer none d →
        before (a+((m:ℝ)-1)*s) ≤ c → before a ≤ c → d ≤ before (a+n*s+s) → ∀ o : History,
          o.Across X none c d →
          (∀ i ≤ n, before (a+i*s) ≤ c → c ≤ before (a+i*s+s) → o.start ∈ J i) →
            -(A*Real.sqrt ((n-m:ℕ)+2)*S.B s) ≤ o.cost (v 0) := by
  filter_upwards [old_floor hS hF,eventually_ge_atTop S.t₀] with s h hs₀
  intro ε C D u a A k n X z J hε hC hk hD hu hJ hA hc m hm c d hcl _ h₁ h₂ h₃ o ho hs
  have hs₁ := hS.t₀_pos.trans_le hs₀
  have hcd : c ≤ d := ho.2.1.symm.trans_le (ho.1.2.2.1.trans_eq ho.2.2)
  obtain ⟨i,hi,h₄,h₅⟩ := layer_panel hs₁ hcl h₂ (hcd.trans h₃)
  have hy : |(o.start:ℝ)-z i| ≤ D*S.W s := hJ i hi (hs i hi h₄ h₅)
  have hd : time d ≤ a+n*s+s := Interior.time_mono h₃
  have hnm : ((n-m:ℕ):ℝ) = n-m := Nat.cast_sub hm
  have hB := hS.pos s hs₁
  have h₆ : -((exitError S D C u k+3)*(Real.sqrt ((n-m:ℕ)+2)*S.B s)) ≤ o.cost (v 0) := by
    have hE : 0 ≤ exitError S D C u k+3 := by
      have := exit_error_pos hS hD hu hC (k := k)
      linarith
    rcases Nat.eq_zero_or_pos m with rfl | hm₀
    · -- the first slab starts at a
      have h₆ := h ε C D u _ _ k n X o hε hC hk hD hu (hc 0 n i (by omega) hi) ho.1
        (by rw [ho.2.1,Nat.cast_zero,zero_mul,add_zero]; exact Interior.time_mono h₂)
        (by rw [ho.2.2,Nat.cast_zero]; linarith) hy
      have h₈ : Real.sqrt ((n:ℝ)+1) ≤ Real.sqrt ((n-0:ℕ)+2) := by
        rw [Nat.sub_zero]
        exact Real.sqrt_le_sqrt (by linarith)
      have h₉ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₈ hB.le) hE
      linarith
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm₀.ne'
      have e₁ : a+((m.succ:ℝ)-1)*s = a+m*s := by push_cast; ring
      have e₂ : (((n-m:ℕ):ℝ)+1) = ((n-m.succ:ℕ):ℝ)+2 := by
        rw [hnm,Nat.cast_sub (Nat.le_of_succ_le hm)]; push_cast; ring
      rw [e₁] at h₁
      have h₆ := h ε C D u _ _ k (n-m) X o hε hC hk hD hu (hc m (n-m) i (by omega) hi) ho.1
        (by rw [ho.2.1]; exact Interior.time_mono h₁)
        (by rw [ho.2.2,e₂,hnm]; push_cast at hd ⊢; linarith) hy
      rw [e₂] at h₆
      linarith
  have h₇ : (exitError S D C u k+3)*(Real.sqrt ((n-m:ℕ)+2)*S.B s) ≤
      A*(Real.sqrt ((n-m:ℕ)+2)*S.B s) := mul_le_mul_of_nonneg_right hA (by positivity)
  linarith

end TetrominoDeposition.Shells.Lines
