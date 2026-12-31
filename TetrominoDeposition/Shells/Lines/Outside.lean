/-
Le Chen. The two outside parts of a path that uses an added launch. They give the
hypotheses low and outer of the joined theorem. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Absorb
public import TetrominoDeposition.Shells.Lines.Fit
public import TetrominoDeposition.Shells.Lines.Hits

@[expose] public section
noncomputable section

open Filter Set

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open Diameter (splice_before_lt_after)
open Variables (Scales Shape)
open Interior (CostComparison exitError)

variable {S : Scales} {v : ℝ → ℝ} {F : Shape} {B₀ : ℝ}

/-- One old part over j+1 panels with one end in a box. -/
theorem outer_piece (hS : S.Physical v) (hF : F.Valid S v B₀) :
    ∀ᶠ s : ℝ in atTop, ∀ (ε C D u a y r R β κ G τ : ℝ) (k j : ℕ) (X : AxisZ) (p : History),
      ε ∈ Ioo (0:ℝ) (1/4) → 1 ≤ C → 1 ≤ k → 0 < D → 1 ≤ u → Cutting X →
      CostComparison S (v 0) F ε C k a (((j:ℝ)+1)*s) y u X → p.Valid X none →
      a ≤ time p.first → time p.last ≤ a+((j:ℝ)+1)*s →
      min |(p.start:ℝ)-y| |(p.finish:ℝ)-y| ≤ D*S.W s →
      0 < S.B r → 1 ≤ R → 0 ≤ G → exitError S D C u k+3 ≤ R →
      exitError S (wider S F D C u (G*S.B r/S.B (((j:ℝ)+1)*s)) k) C u k+3 ≤ R →
      R*S.B s ≤ κ*S.B r → R*S.B s ≤ S.B r →
      (3*R*S.B s*j ≤ (G+1)*S.B r →
        ((j:ℝ)+1)*s ≤ τ*r ∧ S.B (((j:ℝ)+1)*s) ≤ β*S.B r) →
      -(R*S.B s) ≤ p.cost (v 0)+4*R*S.B s*j ∧
        (p.cost (v 0)+4*R*S.B s*j ≤ G*S.B r → ((j:ℝ)+1)*s ≤ τ*r ∧
          ∀ c, p.On none c → |(p.site c:ℝ)-p.finish| ≤
            2*F.C*(G*β+2*(κ*(G+2*κ)))*S.W r) := by
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp (part_floor hS hF)
  filter_upwards [outer_near hS hF,eventually_ge_atTop T₀,eventually_ge_atTop S.t₀] with s hO hs hs₀
  intro ε C D u a y r R β κ G τ k j X p hε hC hk hD hu cut h hp h₁ h₂ hm hBr hR₁ hG hR hRw hκ hκ₁
    hfit
  have hs₁ := hS.t₀_pos.trans_le hs₀
  have hj : (0:ℝ) ≤ j := j.cast_nonneg
  have hle : s ≤ ((j:ℝ)+1)*s := le_mul_of_one_le_left hs₁.le (by linarith)
  have hb := hS.pos s hs₁
  have hB := hS.pos _ (hs₁.trans_le hle)
  have hR₀ : 0 ≤ R := by linarith
  have hfl := hT₀ _ (hs.trans hle) ε C D u a y k X p hε hC hk hD hu h hp h₁ h₂
    (hm.trans (mul_le_mul_of_nonneg_left (hS.W_mono hs₁ hle) hD.le))
  have hq : Real.sqrt ((j:ℝ)+1) ≤ j+1 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have g₁ := mul_le_mul hR ((scale_sqrt hS hs₀ j).1.trans
    (mul_le_mul_of_nonneg_right hq hb.le)) hB.le hR₀
  have g₂ : 0 ≤ R*S.B s*j := by positivity
  refine ⟨by linarith,fun hc => ?_⟩
  obtain ⟨e₁,e₂⟩ := hfit (by linarith)
  exact ⟨e₁,hO ε C D u a y r R β κ G k j X p hε hC hk hD hu cut h hp h₁ h₂ hm hBr hR₁ hG hR hRw e₂
    hκ hc⟩

/-- No added launch is used before the first one of the list, and none after the last. -/
theorem Listed.outside {N : Set (ℝ × Tag)} {p : History} {n : ℕ} {q : ℕ → ℝ × Tag}
    (h : Listed N p n q) :
    Unused N p p.first (before (q 0).1) ∧ Unused N p (after (q n).1) p.last := by
  constructor
  · intro w hw h₁ h₂ h₃
    obtain ⟨i,hi,rfl⟩ := h.all w ⟨hw,h₁,h₂.trans ((splice_before_lt_after _).le.trans
      (h.hit 0 n.zero_le).2.2.1),h₃⟩
    exact (lt_of_after_le h₂).not_ge (h.le i.zero_le hi)
  · intro w hw h₁ h₂ h₃
    obtain ⟨i,hi,rfl⟩ := h.all w ⟨hw,(h.hit n le_rfl).2.1.trans
      ((splice_before_lt_after _).le.trans h₁),h₂,h₃⟩
    exact (lt_of_after_le h₁).not_ge (h.le hi le_rfl)

/-- The hypotheses low and outer of Listed.single, with O = R b(s) and σ = 4 R b(s). -/
theorem outside (hS : S.Physical v) (hF : F.Valid S v B₀) :
    ∀ᶠ s : ℝ in atTop, ∀ (ε C D u a y y' r d R β κ G τ : ℝ) (k K n : ℕ) (X Y : AxisZ)
        (N : Set (ℝ × Tag)) (p : History) (q : ℕ → ℝ × Tag) (m : ℕ → ℕ),
      ε ∈ Ioo (0:ℝ) (1/4) → 1 ≤ C → 1 ≤ k → 0 < D → 1 ≤ u → Cutting X → Cutting Y →
      More X Y N → Listed N p n q → p.Valid Y none → before a ≤ p.first →
      p.last ≤ after (a+d*r) → K*s = d*r →
      (∀ i ≤ n, m i < K ∧ a+m i*s ≤ (q i).1 ∧ (q i).1 < a+m i*s+s) →
      CostComparison S (v 0) F ε C k a (((m 0:ℝ)+1)*s) y u X →
      CostComparison S (v 0) F ε C k (a+m n*s) ((((K-m n-1:ℕ):ℝ)+1)*s) y' u X →
      |(p.site (before (q 0).1):ℝ)-y| ≤ D*S.W s → |(p.site (after (q n).1):ℝ)-y'| ≤ D*S.W s →
      0 < S.B r → 1 ≤ R → 0 ≤ G → exitError S D C u k+3 ≤ R →
      (∀ j : ℕ, exitError S (wider S F D C u (G*S.B r/S.B (((j:ℝ)+1)*s)) k) C u k+3 ≤ R) →
      R*S.B s ≤ κ*S.B r → R*S.B s ≤ S.B r →
      (∀ j : ℕ, 3*R*S.B s*j ≤ (G+1)*S.B r →
        ((j:ℝ)+1)*s ≤ τ*r ∧ S.B (((j:ℝ)+1)*s) ≤ β*S.B r) →
      let ρ := 2*F.C*(G*β+2*(κ*(G+2*κ)))
      let c₀ := (p.restrict p.first (before (q 0).1)).cost (v 0)+4*R*S.B s*m 0
      let c₁ := (p.restrict (after (q n).1) p.last).cost (v 0)+4*R*S.B s*((K:ℝ)-m n-1)
      (-(R*S.B s) ≤ c₀ ∧ -(R*S.B s) ≤ c₁) ∧
      (c₀ ≤ G*S.B r → ((m 0:ℝ)+1)*s ≤ τ*r ∧ ∀ b, p.On none b → b ≤ before (q 0).1 →
        |(p.site b:ℝ)-p.site (before (q 0).1)| ≤ 2*ρ*S.W r) ∧
      (c₁ ≤ G*S.B r → ((K:ℝ)-m n)*s ≤ τ*r ∧ ∀ b, p.On none b → after (q n).1 ≤ b →
        |(p.site b:ℝ)-p.site (after (q n).1)| ≤ 2*ρ*S.W r) := by
  filter_upwards [outer_piece hS hF] with s hO
  intro ε C D u a y y' r d R β κ G τ k K n X Y N p q m hε hC hk hD hu cX cY hM hl hp h₀ h₁ hKs hm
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
  have hρ : 0 ≤ ρ*S.W r → ∀ x : ℝ, x ≤ ρ*S.W r → x ≤ 2*ρ*S.W r := fun h x hx => by linarith
  have A := hO ε C D u a y r R β κ G τ k (m 0) X _ hε hC hk hD hu cX hc v₀
    (by rw [f₀]; exact t₀) (by rw [l₀]; change (q 0).1 ≤ _; linarith)
    (min_le_iff.mpr (.inr (by rw [e₀]; exact hy))) hBr hR₁ hG hR (hRw _) hκ hκ₁ (hfit _)
  have B := hO ε C D u (a+m n*s) y' r R β κ G τ k (K-m n-1) X _ hε hC hk hD hu cX hc' v₁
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

end TetrominoDeposition.Shells.Lines
