/-
Le Chen. Transport the closed moving strip and its reward set, including the default. Book,
Chapter 16 (E:tt-strip-cost).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinement.CopiesCut

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function

namespace TetrominoDeposition.Cell.PhysicalConfinement

open Graphical Chord

variable {X Y : Counts × Marks} {a t : Time} {k x y q : ℤ} {cs : List ℤ}

private lemma relative_position (z b : ℝ) (a t r : Time) (p k : ℤ) :
    (↑(p+k) : ℝ) - (z+k) - modBackAge a t (a+r) * b ^ 2 / (t : ℝ) =
      p - z - modBackAge 0 t r * b ^ 2 / (t : ℝ) := by
  simp only [modBackAge, Int.cast_add, NNReal.coe_add, NNReal.coe_zero]
  ring

lemma Moves.strip (h : Moves X Y a k) (z b ζ : ℝ) :
    inPhysicalStrip X.1 X.2 0 t z b ζ cs x y q ↔
      inPhysicalStrip Y.1 Y.2 a t (z+k) b ζ cs (x+k) (y+k) q := by
  unfold inPhysicalStrip
  simp only [zero_add]
  constructor
  · intro hX R e P hR hcut
    obtain ⟨r,rfl⟩ := exists_add_of_le hR.1
    obtain ⟨p,rfl⟩ : ∃ p, P = p+k := ⟨P-k, by omega⟩
    have hr := (add_le_add_iff_left a).mp hR.2
    rw [relative_position]
    exact hX r e p ⟨bot_le,hr⟩ ((h.cut hr e).mpr hcut)
  intro hY r e p hr hcut
  rw [← relative_position z b a t r p k]
  exact hY (a+r) e (p+k) ⟨le_self_add, add_le_add_right hr.2 a⟩ ((h.cut hr.2 e).mp hcut)

lemma Moves.values (h : Moves X Y a k) (t : Time) (z v₀ b ζ K : ℝ) :
    physicalStripValues X.1 X.2 0 t z v₀ b ζ K =
      physicalStripValues Y.1 Y.2 a t (z+k) v₀ b ζ K := by
  ext u
  simp only [physicalStripValues,mem_insert_iff,mem_ofPred_eq,zero_add]
  apply or_congr_right
  constructor
  · rintro ⟨x,y,q,cs,hr,hs,hu⟩
    exact ⟨x+k,y+k,q,cs,(h.window t x y q cs).mp hr,(h.strip z b ζ).mp hs,hu⟩
  rintro ⟨X',Y',q,cs,hr,hs,hu⟩
  obtain ⟨x,rfl⟩ : ∃ x, X' = x+k := ⟨X'-k, by omega⟩
  obtain ⟨y,rfl⟩ : ∃ y, Y' = y+k := ⟨Y'-k, by omega⟩
  exact ⟨x,y,q,cs,(h.window t x y q cs).mpr hr,(h.strip z b ζ).mpr hs,hu⟩

end TetrominoDeposition.Cell.PhysicalConfinement
