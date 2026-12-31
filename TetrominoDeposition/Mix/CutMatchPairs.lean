/-
Le Chen. A part of the proof: `Exchange/MatchPairs` (X10) with the units
of space and of cost apart. Only the declarations that contain the units are here; the others
are imported.
-/
module

public import TetrominoDeposition.Exchange.MatchPairs
public import TetrominoDeposition.Mix.CutMatchStrips
public import TetrominoDeposition.Exchange.MatchStrips

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.CutMatching

open Exchange Exchange.Match

open Cell (AxisZ Tag)
open Shells Shells.Variables Shells.Lines

variable {S : Spans} {v a a' d d' e s s' D r : ℝ} {p : History} {t₀ t₁ u₀ u₁ : ℝ}

/-- The site at the end of a portion is within (D+(1+D)e) W of the cut. -/
lemma Follow.stop_near {l : Datum} (h : Follow S v a d e s D r l p t₀ t₁) (hW : 0 < S.W r)
    (hD : |l.2.1| ≤ D) : |(p.site (after t₁):ℝ)| ≤ (D+(1+D)*e)*S.W r := by
  have h1 := abs_sub_abs_le_abs_sub ((p.site (after t₁):ℝ)/S.W r) l.2.1
  have h2 := h.stop
  have h3 : |(p.site (after t₁):ℝ)/S.W r| ≤ D+(1+D)*e := by linarith
  rwa [abs_div,abs_of_pos hW,div_le_iff₀ hW] at h3

/-- The same line in two strips with a common face. The bound hA on the cost of the piece
between them is the one of `joins_upper`. -/
theorem Follow.same_index {X Y : AxisZ} {o : ZeroOption} {k : ℕ} {l l' : Fin k → Datum}
    {i j : Fin k}
    {K A L δ δ' η : ℝ} (h : Follow S v a d e s D r (l i) p t₀ t₁)
    (h' : Follow S v a' d' e s' D r (l' j) p u₀ u₁) (ha : a+d*r = a') (hY : Cutting Y)
    (hp : p.Valid Y o) (o1 : p.On o (after t₁)) (o0 : p.On o (before u₀)) (hcd : t₁ < u₀)
    (hs : SeesSame Y X p (after t₁) (before u₀))
    (hT : BoundedPaths X o v r (S.W r) (S.B r) 8 K A L δ' η) (n₁ : |t₁| ≤ 8*r)
    (n₂ : |u₀| ≤ 8*r) (hr : 0 ≤ r) (hW : 0 < S.W r) (hK : D+(1+D)*e ≤ K) (hδ : 2*e ≤ δ')
    (hA : (p.restrict (after t₁) (before u₀)).cost v ≤ A*S.B r) (hl : Allowed D δ d l)
    (he : ∀ i, (l' i).1 = (l i).2.1) (hf : 2*((1+D)*e)+η < δ) : i = j :=
  join_index hY hp o1 o0 hcd hs hT n₁ n₂
    ((h.stop_near hW (hl.1 i).2.1).trans (mul_le_mul_of_nonneg_right hK hW.le))
    ((h.gap h' ha).trans (mul_le_mul_of_nonneg_right hδ hr)) hW hA
    (fun i j hij => (hl.2 i j hij).2) he h.stop h'.start hf

end TetrominoDeposition.Mix.CutMatching
