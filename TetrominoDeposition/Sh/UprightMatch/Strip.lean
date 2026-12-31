/-
Le Chen. T:sh-order, I14b, I14c. The bar form of Exchange/MatchStrip.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Sh.UprightMatch.Four
public import TetrominoDeposition.Exchange.OptionsMiddle
public import TetrominoDeposition.Shells.LinesTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match

open Cell (AxisZ Tag)
open Shells Shells.Variables Shells.PassageAgreement Shells.Lines

variable {Y : AxisZ} {o : ZeroOption} {p : History} {Q N : Set (ℝ × Tag)}

/-- A path that stands at a launch just before it uses this launch, also by a stay. -/
lemma uses_of_used (hY : Cutting Y) (hp : p.Valid Y o) {t₀ t₁ : ℝ}
    (h0 : p.On o (before t₀)) (h1 : p.On o (after t₁)) (h01 : t₀ ≤ t₁)
    (hQ : ∀ q ∈ Q, Launch Y q.1 q.2) (hN : ∀ q ∈ Q, q.1 = t₀ → q ∈ N) (hu : Used Q p t₀) :
    ∃ q ∈ N, (p.restrict (before t₀) (after t₁)).Uses q.1 q.2 := by
  obtain ⟨e,hq⟩ := hu
  have hle : before t₀ ≤ after t₁ := (before_after t₀).le.trans (Interior.cyl_after h01)
  have hr := (cut_endpoints hY hp h0 h1 hle).1.1
  refine ⟨_,hN _ hq rfl,?_⟩
  have hs := cut_site hY hp h0 h1 ⟨le_rfl,hle⟩
  obtain ⟨d,hd,e1,e2⟩ := hr.2.2.2.2.2 (before t₀) (after t₀) (some (p.site (before t₀),e)) le_rfl
    (Interior.cyl_after h01) (.inl ⟨t₀,e,by rw [hs]; exact hQ _ hq,rfl,rfl,by rw [hs]⟩)
  exact ⟨d,hd,by rw [e1]; rfl,e2⟩

/-- The two uses of `Single` for the portion between two used launches of one strip, on
one side of the cut. It costs at least -s-D-e, and if it costs at most -s+H, it follows
one line through the strip at nearly full cost. -/
theorem strip_portion (hY : Cutting Y) (hp : p.Valid Y o) {S : Scales}
    {v a r d e s H D δ : ℝ} {k : ℕ} {l : Fin k → Datum} (hl : Single S v a r d e s H l N Y)
    (hA : Allowed D δ d l) (hB : 0 ≤ S.B r) (hH : 0 ≤ H+D+e)
    (hQ : ∀ q ∈ Q, Launch Y q.1 q.2) {t₀ t₁ : ℝ} (hN : ∀ q ∈ Q, q.1 = t₀ → q ∈ N)
    (h0 : p.On o (before t₀)) (h1 : p.On o (after t₁)) (h01 : t₀ ≤ t₁) (hu : Used Q p t₀)
    (ha : a ≤ t₀) (hb : t₁ ≤ a+d*r) (hz : t₁ < 0 ∨ 0 < t₀) :
    let q := p.restrict (before t₀) (after t₁)
    (-(D+e)-s)*S.B r ≤ (cost v q) ∧ ((cost v q) ≤ (H-s)*S.B r →
      t₀ ≤ a+e*r ∧ a+(d-e)*r ≤ t₁ ∧
        ∃ i, Near S a r d e (l i) q ∧ (-s+(l i).2.2-e)*S.B r ≤ (cost v q)) := by
  intro q
  have hle : before t₀ ≤ after t₁ := (before_after t₀).le.trans (Interior.cyl_after h01)
  have hq := outer_ordinary (cut_endpoints hY hp h0 h1 hle).1
    (hz.imp (fun h => (after_le_before.mpr h).trans le_rfl)
      fun h => (after_le_before.mpr h).trans le_rfl)
  have h3 : (cost v q) ≤ (H-s)*S.B r → t₀ ≤ a+e*r ∧ a+(d-e)*r ≤ t₁ ∧
      ∃ i, Near S a r d e (l i) q ∧ (-s+(l i).2.2-e)*S.B r ≤ (cost v q) := fun h =>
    hl q hq.1 (Interior.cyl_before ha) (Interior.cyl_after hb)
      (uses_of_used hY hp h0 h1 h01 hQ hN hu) (by rwa [neg_add_eq_sub])
  refine ⟨?_,h3⟩
  rcases le_total ((cost v q)) ((H-s)*S.B r) with h | h
  · obtain ⟨_,_,i,_,h4⟩ := h3 h
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hB) h4
    linarith [(abs_le.mp (hA.1 i).2.2.2).1]
  · exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hB) h

end TetrominoDeposition.Sh.Upright.MatchPort
