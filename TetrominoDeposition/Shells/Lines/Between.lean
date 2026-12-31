/-
Le Chen. The part of a path between two successive added launches that it uses, when it
leaves the tube of the second. This is the hypothesis dear of the joined theorem. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Absorb
public import TetrominoDeposition.Shells.Lines.Away
public import TetrominoDeposition.Shells.Lines.Boxes
public import TetrominoDeposition.Shells.Lines.Hits
public import TetrominoDeposition.Shells.Lines.Join

@[expose] public section
noncomputable section

open Filter Set

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open Diameter (splice_before_lt_after)
open Variables (Scales Shape)
open Interior (CostComparison exitError)

/-- Between two successive launches of the list no added launch is used. -/
theorem Listed.between {N : Set (ℝ × Tag)} {p : History} {n : ℕ} {q : ℕ → ℝ × Tag}
    (h : Listed N p n q) {i : ℕ} (hi : i < n) :
    Unused N p (after (q i).1) (before (q (i+1)).1) := by
  intro w hw h₁ h₂ h₃
  obtain ⟨j,hj,rfl⟩ := h.all w ⟨hw,(h.hit i hi.le).2.1.trans
    ((splice_before_lt_after _).le.trans h₁),h₂.trans ((splice_before_lt_after _).le.trans
      (h.hit (i+1) hi).2.2.1),h₃⟩
  have a₁ : i < j := by
    by_contra! hh
    exact (lt_of_after_le h₁).not_ge (h.le hh hi.le)
  have a₂ : j < i+1 := by
    by_contra! hh
    exact (lt_of_after_le h₂).not_ge (h.le hh hj)
  omega

variable {S : Scales} {v : ℝ → ℝ} {F : Shape} {B₀ : ℝ}

/-- The constants: R for the saving of a panel, θ for the number of panels of a short part,
β for its scale, δ for the distance of the site off the tube from the end. -/
theorem between_dear (hS : S.Physical v) (hF : F.Valid S v B₀) :
    ∀ᶠ s : ℝ in atTop, ∀ (ε C D D₀ u a y y' r d t g ρ R δ β θ κ M : ℝ) (k K n i : ℕ)
        (X Y : AxisZ) (N : Set (ℝ × Tag)) (p : History) (q : ℕ → ℝ × Tag) (m : ℕ → ℕ)
        (l : Datum),
      ε ∈ Ioo (0:ℝ) (1/4) → 1 ≤ C → 1 ≤ k → 0 < D → 1 ≤ u → Cutting X → Cutting Y →
      More X Y N → Listed N p n q → p.Valid Y none →
      0 < r → 0 < d → 0 < t → s = r*t → K*t = d → |l.2.1-l.1| ≤ D₀*d → 0 ≤ D₀ →
      (∀ i ≤ n, m i < K ∧ a+m i*s ≤ (q i).1 ∧ (q i).1 < a+m i*s+s) → i < n →
      CostComparison S (v 0) F ε C k (a+m i*s) ((((m (i+1)-m i:ℕ):ℝ)+1)*s) y u X →
      CostComparison S (v 0) F ε C k (a+m i*s) ((((m (i+1)-m i:ℕ):ℝ)+1)*s) y' u X →
      |(p.site (after (q i).1):ℝ)-y| ≤ D*S.W s →
      |(p.site (before (q (i+1)).1):ℝ)-y'| ≤ D*S.W s →
      |(p.site (before (q (i+1)).1):ℝ)-S.W r*l.at d (m (i+1)*t)| ≤ ρ*S.W r →
      exitError S D C u k+3 ≤ R → 0 < β → 0 ≤ δ → 7*R*S.B s ≤ κ*S.B r →
      δ*S.W r+1 ≤ (g-2*D₀*t-ρ-D₀*(θ*d+t))*S.W r →
      (∀ j : ℕ, (j:ℝ) < θ*K → S.B (((j:ℝ)+1)*s) ≤ β*S.B r) →
      (M+κ)*S.B r ≤ 3*R*(θ*K)*S.B s → M+κ ≤ δ/(2*F.C*β) →
      (∃ b, IsLayer none b ∧ before (q i).1 ≤ b ∧ b ≤ before (q (i+1)).1 ∧
        ∃ m' < K, before (a+m'*s) ≤ b ∧ b ≤ before (a+m'*s+s) ∧
          p.site b ∉ tube (S.W r) g d t l m') →
        M*S.B r ≤ rest p (v 0) (4*R*S.B s) q m i := by
  filter_upwards [old_dear_paid hS hF,eventually_ge_atTop S.t₀] with s hO hs₀
  intro ε C D D₀ u a y y' r d t g ρ R δ β θ κ M k K n i X Y N p q m l hε hC hk hD hu cX cY hM hl hp
    hr hd ht hst hKt hz hD₀ hm hi hc hc' hy hy' hbox hR hβ hδ hκ hfar hsc long short
    ⟨b,hb,h₀,h₁,m',_,h₂,h₃,ho⟩
  have hs := hS.t₀_pos.trans_le hs₀
  have hW := hS.W_pos hr
  have hlt := hl.lt i (i+1) i.lt_succ_self hi
  have H₀ := hl.hit i hi.le
  have H₁ := hl.hit (i+1) hi
  obtain ⟨-,p₀,p₀'⟩ := hm i hi.le
  obtain ⟨-,p₁,p₁'⟩ := hm (i+1) hi
  have hmm := hl.panel_le hs hm i.le_succ hi
  have hj : ((m (i+1)-m i:ℕ):ℝ) = m (i+1)-m i := Nat.cast_sub hmm
  have la : IsLayer none (after (q i).1) := .inr (.inl rfl)
  have lb : IsLayer none (before (q (i+1)).1) := .inl rfl
  have hle : before (q (i+1)).1 ≤ p.last := (splice_before_lt_after _).le.trans H₁.2.2.1
  have w : p.Within (after (q i).1) (before (q (i+1)).1) :=
    ⟨H₀.2.1.trans (splice_before_lt_after _).le,after_le_before hlt,hle⟩
  obtain ⟨ov,of,ol⟩ := hM.old cY hp la lb w (hl.between hi)
  obtain ⟨-,es,ef⟩ := Diameter.splice_restrict cY hp la lb w
  have hrest : rest p (v 0) (4*R*S.B s) q m i =
      (p.restrict (after (q i).1) (before (q (i+1)).1)).cost (v 0)+
        4*R*S.B s*(((m (i+1)-m i:ℕ):ℝ)-1) := by rw [hj]; rfl
  rw [hrest]
  refine hO ε C D u (a+m i*s) y y' r R δ β θ κ M k K (m (i+1)-m i) X _ hε hC hk hD hu cX hc hc' ov
    (by rw [of]; exact p₀) (by rw [ol,hj]; change (q (i+1)).1 ≤ _; linarith)
    (by rw [es]; exact hy) (by rw [ef]; exact hy') (hS.pos r hr) hR hβ hδ hκ
    (fun hsmall => ⟨hsc _ hsmall,?_⟩) long short
  have hψ : (q (i+1)).1-(q i).1 ≤ (θ*d+t)*r := by
    have h₄ : ((m (i+1)-m i:ℕ):ℝ)*s ≤ θ*K*s := mul_le_mul_of_nonneg_right hsmall.le hs.le
    have h₅ : θ*K*s = θ*d*r := by rw [hst,← hKt]; ring
    rw [hj] at h₄
    linarith
  have hend : |(p.site (before (q (i+1)).1):ℝ)/S.W r-l.at d (((q (i+1)).1-a)/r)| ≤
      0+ρ+D₀*t := by
    rw [hst] at p₁ p₁'
    refine launch_near (m := m (i+1)) hW hd hz hD₀ hbox
      (by rw [le_div_iff₀ hr]; linarith) (by rw [div_le_iff₀ hr]; linarith) ?_
    change |(p.site _:ℝ)-p.site _| ≤ 0*S.W r
    simp
  obtain ⟨c,hc₁,hc₂⟩ := leaves_far cY hp hr hW hd hst hz hD₀ H₀.2.1 hle hlt hψ hend hb h₀ h₁ h₂
    h₃ ho
  exact ⟨c,hc₁,le_trans (by linarith) hc₂⟩

end TetrominoDeposition.Shells.Lines
