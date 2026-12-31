/-
Le Chen. T:sh-order, I14b, I14c. The bar form of Exchange/MatchJoins.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Sh.UprightMatch.Entrances

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match

open Cell (AxisZ)
open Shells Shells.Variables Shells.Lines

variable {S : Scales} {Y X : AxisZ} {o : ZeroOption} {p : History}

/-- Any piece of p that sees only X costs at least -L B, from the site bound at its start. -/
lemma piece_low (hY : Cutting Y) (hp : p.Valid Y o) {c d v r W B K A L δ η : ℝ}
    (h1 : p.On o (after c)) (h0 : p.On o (before d)) (hcd : c < d)
    (hs : SeesSame Y X p (after c) (before d)) (hT : Swaps.BoundedPaths X o v r W B 8 K A L δ η)
    (n₁ : |c| ≤ 8*r) (n₂ : |d| ≤ 8*r) (hK : |(p.site (after c):ℝ)| ≤ K*W) :
    -(L*B) ≤ (cost v (p.restrict (after c) (before d))) := by
  have hq := portion_any hY hp h1 h0 (PassageAgreement.after_le_before.mpr hcd) hs
  exact (hT _ hq.1.1 n₁ n₂ (.inl (by rw [hq.2.1]; exact hK))).1

/-- The upper bound of `joins_upper` from the four strips and the crude exteriors. -/
theorem joins_cheap (hY : Cutting Y) (hp : p.Valid Y o) {t₀ t₁ : Fin 4 → ℝ}
    (hlt : ∀ i j, i < j → t₁ i < t₀ j) (h01 : ∀ i, t₀ i ≤ t₁ i)
    (h0 : ∀ i, p.On o (before (t₀ i))) (h1 : ∀ i, p.On o (after (t₁ i)))
    {g m κ x v r e D K A L δ η : ℝ} {a d σ : Fin 4 → ℝ} {l : Fin 4 → Datum}
    (hW : 0 < S.W r) (hB : 0 ≤ S.B r)
    (hV : (cost v p) - g ≤ m - (∑ i, σ i - 1)*S.B r)
    (hu : m - κ - x*S.B r ≤ (cost v (p.restrict p.first (before (t₀ 0)))) - g)
    (hw : κ - x*S.B r ≤ (cost v (p.restrict (after (t₁ 3)) p.last)))
    (hf : ∀ i, Follow S v (a i) (d i) e (σ i) D r (l i) p (t₀ i) (t₁ i))
    (hD : ∀ i, |(l i).2.1| ≤ D ∧ |(l i).2.2| ≤ D) (hK : D+(1+D)*e ≤ K)
    (hs : ∀ i j : Fin 4, i.val+1 = j.val → SeesSame Y X p (after (t₁ i)) (before (t₀ j)))
    (hT : Swaps.BoundedPaths X o v r (S.W r) (S.B r) 8 K A L δ η)
    (n₀ : ∀ i, |t₀ i| ≤ 8*r) (n₁ : ∀ i, |t₁ i| ≤ 8*r) :
    (cost v (p.restrict (after (t₁ 0)) (before (t₀ 1)))) ≤ (1+2*x+4*(D+e)+2*L)*S.B r ∧
      (cost v (p.restrict (after (t₁ 2)) (before (t₀ 3)))) ≤ (1+2*x+4*(D+e)+2*L)*S.B r := by
  have low (i j : Fin 4) (h : i.val+1 = j.val) :
      -(L*S.B r) ≤ (cost v (p.restrict (after (t₁ i)) (before (t₀ j)))) :=
    piece_low hY hp (h1 i) (h0 j) (hlt i j (Fin.lt_def.mpr (by omega))) (hs i j h) hT (n₁ i) (n₀ j)
      (((hf i).stop_near hW (hD i).1).trans (mul_le_mul_of_nonneg_right hK hW.le))
  exact joins_upper hY hp h01 hlt h0 h1 hV hu hw (fun i => (hf i).crude hB (hD i).2)
    (low 0 1 rfl) (low 1 2 rfl) (low 2 3 rfl)

end TetrominoDeposition.Sh.Upright.MatchPort
