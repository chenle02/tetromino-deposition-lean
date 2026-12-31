/-
Le Chen. A part of the proof: `Exchange/MatchJoins` (X10) with the units
of space and of cost apart. Only the declarations that contain the units are here; the others
are imported.
-/
module

public import TetrominoDeposition.Exchange.MatchJoins
public import TetrominoDeposition.Mix.CutMatchEntrances
public import TetrominoDeposition.Exchange.MatchEntrances

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.CutMatching

open Exchange Exchange.Match

open Cell (AxisZ)
open Shells Shells.Variables Shells.Lines

variable {S : Spans} {Y X : AxisZ} {o : ZeroOption} {p : History}

/-- The upper bound of `joins_upper` from the four strips and the crude exteriors. -/
theorem joins_cheap (hY : Cutting Y) (hp : p.Valid Y o) {t₀ t₁ : Fin 4 → ℝ}
    (hlt : ∀ i j, i < j → t₁ i < t₀ j) (h01 : ∀ i, t₀ i ≤ t₁ i)
    (h0 : ∀ i, p.On o (before (t₀ i))) (h1 : ∀ i, p.On o (after (t₁ i)))
    {g m κ x v r e D K A L δ η : ℝ} {a d σ : Fin 4 → ℝ} {l : Fin 4 → Datum}
    (hW : 0 < S.W r) (hB : 0 ≤ S.B r)
    (hV : p.cost v - g ≤ m - (∑ i, σ i - 1)*S.B r)
    (hu : m - κ - x*S.B r ≤ (p.restrict p.first (before (t₀ 0))).cost v - g)
    (hw : κ - x*S.B r ≤ (p.restrict (after (t₁ 3)) p.last).cost v)
    (hf : ∀ i, Follow S v (a i) (d i) e (σ i) D r (l i) p (t₀ i) (t₁ i))
    (hD : ∀ i, |(l i).2.1| ≤ D ∧ |(l i).2.2| ≤ D) (hK : D+(1+D)*e ≤ K)
    (hs : ∀ i j : Fin 4, i.val+1 = j.val → SeesSame Y X p (after (t₁ i)) (before (t₀ j)))
    (hT : BoundedPaths X o v r (S.W r) (S.B r) 8 K A L δ η)
    (n₀ : ∀ i, |t₀ i| ≤ 8*r) (n₁ : ∀ i, |t₁ i| ≤ 8*r) :
    (p.restrict (after (t₁ 0)) (before (t₀ 1))).cost v ≤ (1+2*x+4*(D+e)+2*L)*S.B r ∧
      (p.restrict (after (t₁ 2)) (before (t₀ 3))).cost v ≤ (1+2*x+4*(D+e)+2*L)*S.B r := by
  have low (i j : Fin 4) (h : i.val+1 = j.val) :
      -(L*S.B r) ≤ (p.restrict (after (t₁ i)) (before (t₀ j))).cost v :=
    piece_low hY hp (h1 i) (h0 j) (hlt i j (Fin.lt_def.mpr (by omega))) (hs i j h) hT (n₁ i) (n₀ j)
      (((hf i).stop_near hW (hD i).1).trans (mul_le_mul_of_nonneg_right hK hW.le))
  exact joins_upper hY hp h01 hlt h0 h1 hV hu hw (fun i => (hf i).crude hB (hD i).2)
    (low 0 1 rfl) (low 1 2 rfl) (low 2 3 rfl)

end TetrominoDeposition.Mix.CutMatching
