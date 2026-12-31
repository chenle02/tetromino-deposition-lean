/-
Le Chen. L:mix-a71: parts of a path without added launches, over j+1
panels. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Strip.Cost
public import TetrominoDeposition.Shells.Lines.Older
public import TetrominoDeposition.Shells.Lines.Outside

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.Strip

open Cell (AxisZ Tag)
open Shells Shells.Lines
open Diameter (splice_before_lt_after)

variable {κ : Const}

/-- The scale of j+1 panels. -/
theorem scale_sqrt (U : Units κ) {s : ℝ} (hs : κ.t₀ ≤ U.α*s) (j : ℕ) :
    U.S.B (((j:ℝ)+1)*s) ≤ Real.sqrt ((j:ℝ)+1)*U.S.B s ∧
      U.S.W (((j:ℝ)+1)*s) ≤ ((j:ℝ)+1)*U.S.W s := by
  have hs₀ := U.pos_of_ge hs
  have hj : (0:ℝ) ≤ j := j.cast_nonneg
  have hle : s ≤ ((j:ℝ)+1)*s := le_mul_of_one_le_left hs₀.le (by linarith)
  have hB := U.B_pos s
  have h := (U.B_ratios hs hle).2
  rw [mul_div_cancel_right₀ _ hs₀.ne',div_le_iff₀ hB] at h
  refine ⟨h,?_⟩
  have h₁ := pow_le_pow_left₀ (U.B_pos _).le h 2
  rw [mul_pow,Real.sq_sqrt (by linarith)] at h₁
  exact h₁

/-- An old part over j+1 panels, between two used launches. A long one costs M by the lost
saving, a short one by a site at distance δ W_r from its end. -/
theorem scaled_old_paid :
    Ev κ fun U s => ∀ (ε C D u a y y' r R δ β θ lam M : ℝ) (k K j : ℕ) (X : AxisZ)
      (o : History),
      ε ∈ Ioo (0:ℝ) (1/4) → 1 ≤ C → 1 ≤ k → 0 < D → 1 ≤ u → Cutting X →
      U.Comparison ε C k a (((j:ℝ)+1)*s) y u X →
      U.Comparison ε C k a (((j:ℝ)+1)*s) y' u X →
      o.Valid X none → a ≤ time o.first → time o.last ≤ a+((j:ℝ)+1)*s →
      |(o.start:ℝ)-y| ≤ D*U.S.W s → |(o.finish:ℝ)-y'| ≤ D*U.S.W s →
      0 < U.S.B r → exitError κ D C u k+3 ≤ R → 0 < β → 0 ≤ δ → 7*R*U.S.B s ≤ lam*U.S.B r →
      ((j:ℝ) < θ*K → U.S.B (((j:ℝ)+1)*s) ≤ β*U.S.B r ∧
        ∃ c, o.On none c ∧ δ*U.S.W r ≤ |(o.site c:ℝ)-o.finish|) →
      (M+lam)*U.S.B r ≤ 3*R*(θ*K)*U.S.B s → M+lam ≤ δ/(2*κ.C*β) →
        M*U.S.B r ≤ U.cost o+4*R*U.S.B s*((j:ℝ)-1) := by
  filter_upwards [ev_up (gap_dear.and scaled_part_floor),big_ge κ.t₀] with ⟨U,s⟩ hs hs₀
  dsimp only at hs hs₀ ⊢
  intro ε C D u a y y' r R δ β θ lam M k K j X o hε hC hk hD hu cut h h' ho h₁ h₂ hst hf hBr hR hβ
    hδ hκ far long short
  have hs₁ := U.pos_of_ge hs₀
  have hj : (0:ℝ) ≤ j := j.cast_nonneg
  have hle : s ≤ ((j:ℝ)+1)*s := le_mul_of_one_le_left hs₁.le (by linarith)
  obtain ⟨hG,hP⟩ := hs _ hle
  have hb := U.B_pos s
  have hB := U.B_pos (((j:ℝ)+1)*s)
  have hF₀ : 0 < κ.C := κ.C_pos
  have hE : 0 < exitError κ D C u k := exit_error_pos _ hD hu hC
  have hWm := mul_le_mul_of_nonneg_left (U.W_mono hle) hD.le
  have hst' := hst.trans hWm
  have hf' := hf.trans hWm
  have hq := (scale_sqrt U hs₀ j).1
  have hx : 2*Real.sqrt ((j:ℝ)+1) ≤ j+2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (j:ℝ)+1 by linarith),sq_nonneg (Real.sqrt ((j:ℝ)+1)-1)]
  -- twice the error is at most R (j+2) B(s)
  have he : 2*((exitError κ D C u k+3)*U.S.B (((j:ℝ)+1)*s)) ≤ R*((j:ℝ)+2)*U.S.B s := by
    have hR' : 0 ≤ R := by linarith
    have g₁ := mul_le_mul hR hq hB.le hR'
    have g₂ := mul_le_mul_of_nonneg_right hx (mul_nonneg hR' hb.le)
    linarith
  have hR₀ : 0 ≤ R*U.S.B s := mul_nonneg (by linarith) hb.le
  have hRj : 0 ≤ R*U.S.B s*j := mul_nonneg hR₀ hj
  rcases lt_or_ge (j:ℝ) (θ*K) with hlt | hge
  · obtain ⟨hβB,c,hc,hd⟩ := far hlt
    have g := hG ε C D u a y y' _ k X o c hε hC hk hD hu cut h h' ho h₁ h₂ hc hst' hf' hd
    have hW : U.S.W r = U.S.B r*U.S.B r := U.W_eq _
    have g₁ : δ/(2*κ.C*β)*U.S.B r ≤ δ*U.S.W r/(2*κ.C*U.S.B (((j:ℝ)+1)*s)) := by
      rw [hW,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left hβB (show 0 ≤ δ*U.S.B r*(2*κ.C) by positivity)
      linarith
    have g₂ := mul_le_mul_of_nonneg_right short hBr.le
    linarith
  · have g := hP ε C D u a y k X o hε hC hk hD hu h ho h₁ h₂ (min_le_iff.mpr (.inl hst'))
    have g₁ := mul_le_mul_of_nonneg_left hge (show 0 ≤ 3*(R*U.S.B s) by linarith)
    have g₂ : 0 ≤ (exitError κ D C u k+3)*U.S.B (((j:ℝ)+1)*s) := by positivity
    linarith

/-- A cheap outside part over j+1 panels, with its last end in a box, stays near this end. -/
theorem scaled_outer_near :
    Ev κ fun U s => ∀ (ε C D u a y r R β lam G : ℝ) (k j : ℕ) (X : AxisZ) (p : History),
      ε ∈ Ioo (0:ℝ) (1/4) → 1 ≤ C → 1 ≤ k → 0 < D → 1 ≤ u → Cutting X →
      U.Comparison ε C k a (((j:ℝ)+1)*s) y u X → p.Valid X none →
      a ≤ time p.first → time p.last ≤ a+((j:ℝ)+1)*s →
      min |(p.start:ℝ)-y| |(p.finish:ℝ)-y| ≤ D*U.S.W s →
      0 < U.S.B r → 1 ≤ R → 0 ≤ G → exitError κ D C u k+3 ≤ R →
      exitError κ (wider κ D C u (G*U.S.B r/U.S.B (((j:ℝ)+1)*s)) k) C u k+3 ≤ R →
      U.S.B (((j:ℝ)+1)*s) ≤ β*U.S.B r → R*U.S.B s ≤ lam*U.S.B r →
      U.cost p+4*R*U.S.B s*j ≤ G*U.S.B r →
        ∀ c, p.On none c → |(p.site c:ℝ)-p.finish| ≤
          2*κ.C*(G*β+2*(lam*(G+2*lam)))*U.S.W r := by
  filter_upwards [ev_up (scaled_outer_range.and scaled_part_floor),big_ge κ.t₀] with ⟨U,s⟩ hs hs₀
  dsimp only at hs hs₀ ⊢
  intro ε C D u a y r R β lam G k j X p hε hC hk hD hu cut h hp h₁ h₂ hm hBr hR₁ hG hR hRw hβ hκ hc
    c hc'
  have hs₁ := U.pos_of_ge hs₀
  have hj : (0:ℝ) ≤ j := j.cast_nonneg
  have hle : s ≤ ((j:ℝ)+1)*s := le_mul_of_one_le_left hs₁.le (by linarith)
  obtain ⟨hO,hP⟩ := hs _ hle
  have hb := U.B_pos s
  have hB := U.B_pos (((j:ℝ)+1)*s)
  have hF₀ : 0 < κ.C := κ.C_pos
  have hm' := hm.trans (mul_le_mul_of_nonneg_left (U.W_mono hle) hD.le)
  obtain ⟨hq,hqW⟩ := scale_sqrt U hs₀ j
  have hRb : 0 ≤ R*U.S.B s := by positivity
  have hRj : 0 ≤ R*U.S.B s*j := mul_nonneg hRb hj
  -- the number of panels
  have hfl := hP ε C D u a y k X p hε hC hk hD hu h hp h₁ h₂ hm'
  have hn : 3*(R*U.S.B s*j) ≤ G*U.S.B r+2*(R*U.S.B s) := by
    have h₃ : -(R*1*Real.sqrt ((j:ℝ)+2)*U.S.B s) ≤ U.cost p := by
      have h₄ : (exitError κ D C u k+3)*U.S.B (((j:ℝ)+1)*s) ≤
          R*(Real.sqrt ((j:ℝ)+2)*U.S.B s) := by
        refine mul_le_mul hR (hq.trans ?_) hB.le (by linarith)
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hb.le
      linarith
    have h₅ := gap (R := R) (C := R) (L := 1) j hb.le (by linarith) zero_le_one (by linarith) h₃
    linarith
  have hcost : U.cost p ≤ G*U.S.B r/U.S.B (((j:ℝ)+1)*s)*U.S.B (((j:ℝ)+1)*s) := by
    rw [div_mul_cancel₀ _ hB.ne']
    linarith
  have hr := (hO ε C D u a y _ k X p hε hC hk hD hu cut h hp h₁ h₂ hm' hcost).2.2 c hc'
  refine hr.trans ?_
  set BT := U.S.B (((j:ℝ)+1)*s) with hBT
  set e := exitError κ (wider κ D C u (G*U.S.B r/BT) k) C u k+3 with he
  have hW₁ : U.S.W (((j:ℝ)+1)*s) = BT*BT := U.W_eq _
  have hWs : U.S.W s = U.S.B s*U.S.B s := U.W_eq _
  have hWr : U.S.W r = U.S.B r*U.S.B r := U.W_eq _
  have hbκ : U.S.B s ≤ lam*U.S.B r := (le_mul_of_one_le_left hb.le hR₁).trans hκ
  have hκ₀ : 0 ≤ lam*U.S.B r := hb.le.trans hbκ
  have t₁ : G*U.S.B r/BT*(BT*BT) ≤ G*β*(U.S.B r*U.S.B r) := by
    have : G*U.S.B r/BT*(BT*BT) = G*U.S.B r*BT := by field_simp
    rw [this]
    have := mul_le_mul_of_nonneg_left hβ (mul_nonneg hG hBr.le)
    linarith
  have t₂ : e*(BT*BT) ≤ lam*(G+2*lam)*(U.S.B r*U.S.B r) := by
    have hW₀ : 0 ≤ BT*BT := by positivity
    rw [hW₁,hWs] at hqW
    calc e*(BT*BT) ≤ R*(((j:ℝ)+1)*(U.S.B s*U.S.B s)) := mul_le_mul hRw hqW hW₀ (by linarith)
      _ = U.S.B s*(R*U.S.B s*j+R*U.S.B s) := by ring
      _ ≤ lam*U.S.B r*(G*U.S.B r+2*(lam*U.S.B r)) := by
          refine mul_le_mul hbκ ?_ (by linarith) hκ₀
          have := mul_nonneg hG hBr.le
          linarith
      _ = _ := by ring
  rw [hW₁,hWr]
  calc 2*κ.C*(G*U.S.B r/BT+2*e)*(BT*BT)
      = 2*κ.C*(G*U.S.B r/BT*(BT*BT)+2*(e*(BT*BT))) := by ring
    _ ≤ 2*κ.C*(G*β*(U.S.B r*U.S.B r)+2*(lam*(G+2*lam)*(U.S.B r*U.S.B r))) := by gcongr
    _ = _ := by ring

lemma b_le (U : Units κ) {x y s r : ℝ} : x*U.b s ≤ y*U.b r ↔ x*U.S.B s ≤ y*U.S.B r := by
  rw [← U.b_eq s,← U.b_eq r,mul_left_comm,mul_left_comm y]
  exact (mul_le_mul_iff_right₀ U.d_pos).symm

lemma b_le' (U : Units κ) {y s r : ℝ} : U.b s ≤ y*U.b r ↔ U.S.B s ≤ y*U.S.B r := by
  simpa using b_le U (x := 1) (y := y) (s := s) (r := r)

theorem b_sqrt (U : Units κ) {s : ℝ} (hs : κ.t₀ ≤ U.α*s) (j : ℕ) :
    U.b (((j:ℝ)+1)*s) ≤ Real.sqrt ((j:ℝ)+1)*U.b s := (b_le' U).2 (scale_sqrt U hs j).1

/-- `scaled_old_paid` with costs in launches. -/
theorem old_dear_paid :
    Ev κ fun U s => ∀ (ε C D u a y y' r R δ β θ lam M : ℝ) (k K j : ℕ) (X : AxisZ)
      (o : History),
      ε ∈ Ioo (0:ℝ) (1/4) → 1 ≤ C → 1 ≤ k → 0 < D → 1 ≤ u → Cutting X →
      U.Comparison ε C k a (((j:ℝ)+1)*s) y u X →
      U.Comparison ε C k a (((j:ℝ)+1)*s) y' u X →
      o.Valid X none → a ≤ time o.first → time o.last ≤ a+((j:ℝ)+1)*s →
      |(o.start:ℝ)-y| ≤ D*U.S.W s → |(o.finish:ℝ)-y'| ≤ D*U.S.W s →
      0 < U.b r → exitError κ D C u k+3 ≤ R → 0 < β → 0 ≤ δ → 7*R*U.b s ≤ lam*U.b r →
      ((j:ℝ) < θ*K → U.b (((j:ℝ)+1)*s) ≤ β*U.b r ∧
        ∃ c, o.On none c ∧ δ*U.S.W r ≤ |(o.site c:ℝ)-o.finish|) →
      (M+lam)*U.b r ≤ 3*R*(θ*K)*U.b s → M+lam ≤ δ/(2*κ.C*β) →
        M*U.b r ≤ o.cost U.v+4*R*U.b s*((j:ℝ)-1) := by
  filter_upwards [scaled_old_paid] with ⟨U,s⟩ h
  dsimp only at h ⊢
  intro ε C D u a y y' r R δ β θ lam M k K j X o h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₀ h₁₁ h₁₂ h₁₃ _ hR hβ
    hδ hl far long short
  have := h ε C D u a y y' r R δ β θ lam M k K j X o h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₀ h₁₁ h₁₂ h₁₃
    (U.B_pos r) hR hβ hδ ((b_le U).1 hl) (fun hj => ⟨(b_le' U).1 (far hj).1,(far hj).2⟩)
    ((b_le U).1 long) short
  rw [Units.cost,← U.b_eq r,← U.b_eq s] at this
  refine le_of_mul_le_mul_left ?_ U.d_pos
  linarith

/-- `scaled_outer_near` with costs in launches. -/
theorem outer_near :
    Ev κ fun U s => ∀ (ε C D u a y r R β lam G : ℝ) (k j : ℕ) (X : AxisZ) (p : History),
      ε ∈ Ioo (0:ℝ) (1/4) → 1 ≤ C → 1 ≤ k → 0 < D → 1 ≤ u → Cutting X →
      U.Comparison ε C k a (((j:ℝ)+1)*s) y u X → p.Valid X none →
      a ≤ time p.first → time p.last ≤ a+((j:ℝ)+1)*s →
      min |(p.start:ℝ)-y| |(p.finish:ℝ)-y| ≤ D*U.S.W s →
      0 < U.b r → 1 ≤ R → 0 ≤ G → exitError κ D C u k+3 ≤ R →
      exitError κ (wider κ D C u (G*U.b r/U.b (((j:ℝ)+1)*s)) k) C u k+3 ≤ R →
      U.b (((j:ℝ)+1)*s) ≤ β*U.b r → R*U.b s ≤ lam*U.b r →
      p.cost U.v+4*R*U.b s*j ≤ G*U.b r →
        ∀ c, p.On none c → |(p.site c:ℝ)-p.finish| ≤
          2*κ.C*(G*β+2*(lam*(G+2*lam)))*U.S.W r := by
  filter_upwards [scaled_outer_near] with ⟨U,s⟩ h
  dsimp only at h ⊢
  intro ε C D u a y r R β lam G k j X p h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₀ hm _ hR hG hE hE' hβ hl hc
  refine h ε C D u a y r R β lam G k j X p h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₀ hm (U.B_pos r) hR hG hE
    ?_ ((b_le' U).1 hβ) ((b_le U).1 hl) ?_
  · rwa [mul_div_assoc,U.b_div,← mul_div_assoc] at hE'
  · rw [Units.cost,← U.b_eq r,← U.b_eq s]
    have := mul_le_mul_of_nonneg_left hc U.d_pos.le
    linarith

/-- On the event of the cost estimates over j+1 panels. -/
theorem old_floor :
    Ev κ fun U s => ∀ (ε C D u a y : ℝ) (k j : ℕ) (X : AxisZ) (o : History),
      ε ∈ Ioo (0:ℝ) (1/4) → 1 ≤ C → 1 ≤ k → 0 < D → 1 ≤ u →
      U.Comparison ε C k a (((j:ℝ)+1)*s) y u X → o.Valid X none →
      a ≤ time o.first → time o.last ≤ a+((j:ℝ)+1)*s → |(o.start:ℝ)-y| ≤ D*U.S.W s →
        -((exitError κ D C u k+3)*Real.sqrt ((j:ℝ)+1)*U.b s) ≤ o.cost U.v := by
  filter_upwards [ev_up part_floor,big_ge κ.t₀] with ⟨U,s⟩ hs hs₀
  dsimp only at hs hs₀ ⊢
  intro ε C D u a y k j X o hε hC hk hD hu hc ho h₁ h₂ hy
  have hs₁ := U.pos_of_ge hs₀
  have hj : (0:ℝ) ≤ j := j.cast_nonneg
  have hle : s ≤ ((j:ℝ)+1)*s := le_mul_of_one_le_left hs₁.le (by linarith)
  have hB := U.b_pos s
  have hE : 0 < exitError κ D C u k := exit_error_pos _ hD hu hC
  have hr := (U.b_ratios hs₀ hle).2
  rw [mul_div_cancel_right₀ _ hs₁.ne',div_le_iff₀ hB] at hr
  have h := hs _ hle ε C D u a y k X o hε hC hk hD hu hc ho h₁ h₂
    (min_le_iff.mpr (.inl (hy.trans (mul_le_mul_of_nonneg_left (U.W_mono hle) hD.le))))
  have h₃ := mul_le_mul_of_nonneg_left hr (show 0 ≤ exitError κ D C u k+3 by linarith)
  linarith

/-- The hypothesis old of the panel step, from the cost estimates for the slabs of panels
about the centres z of the tube. All slabs start at a or later. -/
theorem old_parts :
    Ev κ fun U s => ∀ (ε C D u a A : ℝ) (k n : ℕ) (X : AxisZ) (z : ℕ → ℝ)
      (J : ℕ → Set ℤ),
      ε ∈ Ioo (0:ℝ) (1/4) → 1 ≤ C → 1 ≤ k → 0 < D → 1 ≤ u →
      (∀ i ≤ n, J i ⊆ siteWindow (z i) (D*U.S.W s)) → exitError κ D C u k+3 ≤ A →
      (∀ m j i : ℕ, m+j ≤ n → i ≤ n →
        U.Comparison ε C k (a+m*s) (((j:ℝ)+1)*s) (z i) u X) →
      ∀ m ≤ n, ∀ c d, IsLayer none c → IsLayer none d →
        before (a+((m:ℝ)-1)*s) ≤ c → before a ≤ c → d ≤ before (a+n*s+s) → ∀ o : History,
          o.Across X none c d →
          (∀ i ≤ n, before (a+i*s) ≤ c → c ≤ before (a+i*s+s) → o.start ∈ J i) →
            -(A*Real.sqrt ((n-m:ℕ)+2)*U.b s) ≤ o.cost U.v := by
  filter_upwards [old_floor,big_ge κ.t₀] with ⟨U,s⟩ h hs₀
  dsimp only at h hs₀ ⊢
  intro ε C D u a A k n X z J hε hC hk hD hu hJ hA hc m hm c d hcl _ h₁ h₂ h₃ o ho hs
  have hs₁ := U.pos_of_ge hs₀
  have hcd : c ≤ d := ho.2.1.symm.trans_le (ho.1.2.2.1.trans_eq ho.2.2)
  obtain ⟨i,hi,h₄,h₅⟩ := layer_panel hs₁ hcl h₂ (hcd.trans h₃)
  have hy : |(o.start:ℝ)-z i| ≤ D*U.S.W s := hJ i hi (hs i hi h₄ h₅)
  have hd : time d ≤ a+n*s+s := Interior.time_mono h₃
  have hnm : ((n-m:ℕ):ℝ) = n-m := Nat.cast_sub hm
  have hB := U.b_pos s
  have h₆ : -((exitError κ D C u k+3)*(Real.sqrt ((n-m:ℕ)+2)*U.b s)) ≤ o.cost U.v := by
    have hE : 0 ≤ exitError κ D C u k+3 := by
      have := exit_error_pos k hD hu hC (κ := κ)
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
  have h₇ : (exitError κ D C u k+3)*(Real.sqrt ((n-m:ℕ)+2)*U.b s) ≤
      A*(Real.sqrt ((n-m:ℕ)+2)*U.b s) := mul_le_mul_of_nonneg_right hA (by positivity)
  linarith

/-- One old part over j+1 panels with one end in a box. -/
theorem outer_piece :
    Ev κ fun U s => ∀ (ε C D u a y r R β lam G τ : ℝ) (k j : ℕ) (X : AxisZ) (p : History),
      ε ∈ Ioo (0:ℝ) (1/4) → 1 ≤ C → 1 ≤ k → 0 < D → 1 ≤ u → Cutting X →
      U.Comparison ε C k a (((j:ℝ)+1)*s) y u X → p.Valid X none →
      a ≤ time p.first → time p.last ≤ a+((j:ℝ)+1)*s →
      min |(p.start:ℝ)-y| |(p.finish:ℝ)-y| ≤ D*U.S.W s →
      0 < U.b r → 1 ≤ R → 0 ≤ G → exitError κ D C u k+3 ≤ R →
      exitError κ (wider κ D C u (G*U.b r/U.b (((j:ℝ)+1)*s)) k) C u k+3 ≤ R →
      R*U.b s ≤ lam*U.b r → R*U.b s ≤ U.b r →
      (3*R*U.b s*j ≤ (G+1)*U.b r →
        ((j:ℝ)+1)*s ≤ τ*r ∧ U.b (((j:ℝ)+1)*s) ≤ β*U.b r) →
      -(R*U.b s) ≤ p.cost U.v+4*R*U.b s*j ∧
        (p.cost U.v+4*R*U.b s*j ≤ G*U.b r → ((j:ℝ)+1)*s ≤ τ*r ∧
          ∀ c, p.On none c → |(p.site c:ℝ)-p.finish| ≤
            2*κ.C*(G*β+2*(lam*(G+2*lam)))*U.S.W r) := by
  filter_upwards [outer_near,ev_up part_floor,big_ge κ.t₀] with ⟨U,s⟩ hO hs hs₀
  dsimp only at hO hs hs₀ ⊢
  intro ε C D u a y r R β lam G τ k j X p hε hC hk hD hu cut h hp h₁ h₂ hm hBr hR₁ hG hR hRw hκ hκ₁
    hfit
  have hs₁ := U.pos_of_ge hs₀
  have hj : (0:ℝ) ≤ j := j.cast_nonneg
  have hle : s ≤ ((j:ℝ)+1)*s := le_mul_of_one_le_left hs₁.le (by linarith)
  have hb := U.b_pos s
  have hB := U.b_pos (((j:ℝ)+1)*s)
  have hR₀ : 0 ≤ R := by linarith
  have hfl := hs _ hle ε C D u a y k X p hε hC hk hD hu h hp h₁ h₂
    (hm.trans (mul_le_mul_of_nonneg_left (U.W_mono hle) hD.le))
  have hq : Real.sqrt ((j:ℝ)+1) ≤ j+1 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have g₁ := mul_le_mul hR ((b_sqrt U hs₀ j).trans
    (mul_le_mul_of_nonneg_right hq hb.le)) hB.le hR₀
  have g₂ : 0 ≤ R*U.b s*j := by positivity
  refine ⟨by linarith,fun hc => ?_⟩
  obtain ⟨e₁,e₂⟩ := hfit (by linarith)
  exact ⟨e₁,hO ε C D u a y r R β lam G k j X p hε hC hk hD hu cut h hp h₁ h₂ hm hBr hR₁ hG hR hRw e₂
    hκ hc⟩

/-- The hypotheses low and outer of Listed.single, with O = R `U.b s` and σ = 4 R `U.b s`. -/
theorem outside :
    Ev κ fun U s => ∀ (ε C D u a y y' r d R β lam G τ : ℝ) (k K n : ℕ) (X Y : AxisZ)
        (N : Set (ℝ × Tag)) (p : History) (q : ℕ → ℝ × Tag) (m : ℕ → ℕ),
      ε ∈ Ioo (0:ℝ) (1/4) → 1 ≤ C → 1 ≤ k → 0 < D → 1 ≤ u → Cutting X → Cutting Y →
      More X Y N → Listed N p n q → p.Valid Y none → before a ≤ p.first →
      p.last ≤ after (a+d*r) → K*s = d*r →
      (∀ i ≤ n, m i < K ∧ a+m i*s ≤ (q i).1 ∧ (q i).1 < a+m i*s+s) →
      U.Comparison ε C k a (((m 0:ℝ)+1)*s) y u X →
      U.Comparison ε C k (a+m n*s) ((((K-m n-1:ℕ):ℝ)+1)*s) y' u X →
      |(p.site (before (q 0).1):ℝ)-y| ≤ D*U.S.W s → |(p.site (after (q n).1):ℝ)-y'| ≤ D*U.S.W s →
      0 < U.b r → 1 ≤ R → 0 ≤ G → exitError κ D C u k+3 ≤ R →
      (∀ j : ℕ, exitError κ (wider κ D C u (G*U.b r/U.b (((j:ℝ)+1)*s)) k) C u k+3 ≤ R) →
      R*U.b s ≤ lam*U.b r → R*U.b s ≤ U.b r →
      (∀ j : ℕ, 3*R*U.b s*j ≤ (G+1)*U.b r →
        ((j:ℝ)+1)*s ≤ τ*r ∧ U.b (((j:ℝ)+1)*s) ≤ β*U.b r) →
      let ρ := 2*κ.C*(G*β+2*(lam*(G+2*lam)))
      let c₀ := (p.restrict p.first (before (q 0).1)).cost U.v+4*R*U.b s*m 0
      let c₁ := (p.restrict (after (q n).1) p.last).cost U.v+4*R*U.b s*((K:ℝ)-m n-1)
      (-(R*U.b s) ≤ c₀ ∧ -(R*U.b s) ≤ c₁) ∧
      (c₀ ≤ G*U.b r → ((m 0:ℝ)+1)*s ≤ τ*r ∧ ∀ b, p.On none b → b ≤ before (q 0).1 →
        |(p.site b:ℝ)-p.site (before (q 0).1)| ≤ 2*ρ*U.S.W r) ∧
      (c₁ ≤ G*U.b r → ((K:ℝ)-m n)*s ≤ τ*r ∧ ∀ b, p.On none b → after (q n).1 ≤ b →
        |(p.site b:ℝ)-p.site (after (q n).1)| ≤ 2*ρ*U.S.W r) := by
  filter_upwards [outer_piece] with ⟨U,s⟩ hO
  dsimp -zeta only at hO ⊢
  intro ε C D u a y y' r d R β lam G τ k K n X Y N p q m hε hC hk hD hu cX cY hM hl hp h₀ h₁ hKs hm
    hc hc' hy hy' hBr hR₁ hG hR hRw hκ hκ₁ hfit ρ c₀ c₁
  obtain ⟨u₀,u₁⟩ := hl.outside
  have H₀ := hl.hit 0 n.zero_le
  have H₁ := hl.hit n le_rfl
  have la : IsLayer none (before (q 0).1) := .inl rfl
  have lb : IsLayer none (after (q n).1) := .inr (.inl rfl)
  have w₀ : p.Within p.first (before (q 0).1) :=
    ⟨le_rfl,H₀.2.1,(splice_before_lt_after _).le.trans H₀.2.2.1⟩
  have w₁ : p.Within (after (q n).1) p.last :=
    ⟨H₁.2.1.trans (splice_before_lt_after _).le,H₁.2.2.1,le_rfl⟩
  obtain ⟨v₀,f₀,l₀⟩ := hM.old cY hp hp.1 la w₀ u₀
  obtain ⟨v₁,f₁,l₁⟩ := hM.old cY hp lb hp.2.1 w₁ u₁
  have s₀ := (cY.1 p none hp _ _ hp.1 la w₀).2
  have s₁ := (cY.1 p none hp _ _ lb hp.2.1 w₁).2
  have e₀ := (Diameter.splice_restrict cY hp hp.1 la w₀).2.2
  have e₁ := (Diameter.splice_restrict cY hp lb hp.2.1 w₁).2.1
  obtain ⟨-,-,p₀⟩ := hm 0 n.zero_le
  obtain ⟨hK,p₁,-⟩ := hm n le_rfl
  have hn : ((K-m n-1:ℕ):ℝ) = K-m n-1 := by
    rw [Nat.sub_sub,Nat.cast_sub hK]
    push_cast
    ring
  have t₀ : a ≤ time p.first := Interior.time_mono h₀
  have t₁ : time p.last ≤ a+d*r := Interior.time_mono h₁
  have hρ : 0 ≤ ρ*U.S.W r → ∀ x : ℝ, x ≤ ρ*U.S.W r → x ≤ 2*ρ*U.S.W r := fun h x hx => by linarith
  have A := hO ε C D u a y r R β lam G τ k (m 0) X _ hε hC hk hD hu cX hc v₀
    (by rw [f₀]; exact t₀) (by rw [l₀]; change (q 0).1 ≤ _; linarith)
    (min_le_iff.mpr (.inr (by rw [e₀]; exact hy))) hBr hR₁ hG hR (hRw _) hκ hκ₁ (hfit _)
  have B := hO ε C D u (a+m n*s) y' r R β lam G τ k (K-m n-1) X _ hε hC hk hD hu cX hc' v₁
    (by rw [f₁]; exact p₁) (by rw [l₁,hn]; linarith)
    (min_le_iff.mpr (.inl (by rw [e₁]; exact hy'))) hBr hR₁ hG hR (hRw _) hκ hκ₁ (hfit _)
  rw [hn] at B
  refine ⟨⟨A.1,B.1⟩,fun h => ?_,fun h => ?_⟩
  · obtain ⟨g₁,g₂⟩ := A.2 h
    refine ⟨g₁,fun b hb hb' => ?_⟩
    have := g₂ b ⟨hb.1,f₀.le.trans hb.2.1,hb'.trans l₀.ge⟩
    rw [s₀ b ⟨hb.2.1,hb'⟩,e₀] at this
    exact hρ ((abs_nonneg _).trans this) _ this
  · obtain ⟨g₁,g₂⟩ := B.2 h
    refine ⟨by linarith,fun b hb hb' => ?_⟩
    have h₂ := g₂ b ⟨hb.1,f₁.le.trans hb',hb.2.2.trans l₁.ge⟩
    have h₃ := g₂ (after (q n).1) ⟨lb,f₁.le,H₁.2.2.1.trans l₁.ge⟩
    rw [s₁ b ⟨hb',hb.2.2⟩] at h₂
    rw [s₁ _ ⟨le_rfl,H₁.2.2.1⟩,abs_sub_comm] at h₃
    exact (abs_sub_le _ _ _).trans (by linarith)

end TetrominoDeposition.Mix.Strip
