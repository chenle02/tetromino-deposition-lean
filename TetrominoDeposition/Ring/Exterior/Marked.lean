/-
Le Chen. The B²-neighbourhoods of the four marked lifts lie in the exterior when L ≥ 64 B²,
and the transfer of exterior traces between cuts of a family with the same exterior letters
and cuts of the duplicated word. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Exterior.Transfer

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring.Exterior

open Graphical Confined Lift FourCover Crossing Returns

/-- A lift whose shift by kL has the residue of c, with c in (−L, L] and
|c| > ⌊L/16⌋, is outside the arc around kL. -/
lemma not_arc {L : ℕ} [NeZero L] {x : ℤ} (k c : ℤ)
    (hc : ((x - k*L : ℤ) : ZMod (2*L)) = (c : ZMod (2*L)))
    (h1 : -(L:ℤ) < c) (h2 : c ≤ L) (h3 : ((L/16 : ℕ) : ℤ) < |c|) : x ∉ arc L k := by
  have : NeZero (2*L) := ⟨by have := NeZero.ne L; omega⟩
  intro hx
  change |ZMod.valMinAbs ((x - k*L : ℤ) : ZMod (2*L))| ≤ ((L/16 : ℕ) : ℤ) at hx
  rw [hc, (ZMod.valMinAbs_spec _ c).mpr ⟨rfl, by push_cast; constructor <;> omega⟩] at hx
  omega

lemma ext_low {L : ℕ} [NeZero L] {y : ℤ} (h1 : ((L/16 : ℕ) : ℤ) < y)
    (h2 : y < L - ((L/16 : ℕ) : ℤ)) : y ∈ exterior L := by
  refine ⟨not_arc 0 y (by simp) (by omega) (by omega) (by rw [abs_of_pos (by omega)]; omega),
    not_arc 1 (y - L) (by push_cast; ring_nf) (by omega) (by omega)
      (by rw [abs_of_neg (by omega)]; omega)⟩

lemma ext_high {L : ℕ} [NeZero L] {y : ℤ} (h1 : (L:ℤ) + ((L/16 : ℕ) : ℤ) < y)
    (h2 : y < 2*L - ((L/16 : ℕ) : ℤ)) : y ∈ exterior L := by
  have e0 : ((2*L : ℕ) : ZMod (2*L)) = 0 := ZMod.natCast_self _
  refine ⟨not_arc 0 (y - 2*L) ?_ (by omega) (by omega) (by rw [abs_of_neg (by omega)]; omega),
    not_arc 1 (y - L) (by push_cast; ring_nf) (by omega) (by omega)
      (by rw [abs_of_pos (by omega)]; omega)⟩
  push_cast at e0 ⊢
  rw [e0]
  ring

/-- The B²-neighbourhoods of the marked lifts lie in the exterior. -/
lemma marked_ball {L : ℕ} [NeZero L] (hL : 64 ≤ L) {W : ℝ} (hW : 64 * W ≤ L) {z : ℤ}
    (hz : z ∈ marked L) : {y : ℤ | |(y : ℝ) - z| ≤ W} ⊆ exterior L := by
  intro y hy
  have hy' : |(y : ℝ) - z| ≤ W := hy
  have hint : 64 * |y - z| ≤ (L : ℤ) := by
    have h : (64:ℝ) * |((y - z : ℤ) : ℝ)| ≤ (L : ℝ) := by push_cast; linarith
    exact_mod_cast h
  have a1 := le_abs_self (y - z)
  have a2 := neg_abs_le (y - z)
  rcases hz with rfl | rfl | rfl | rfl
  · exact ext_low (by omega) (by omega)
  · exact ext_low (by omega) (by omega)
  · exact ext_high (by omega) (by omega)
  · exact ext_high (by omega) (by omega)

open scoped Classical in
/-- The predicate of `part`. -/
def partP (L : ℕ) (a : Letter (2*L)) : Bool := decide (((a.1.val : ℕ) : ℤ) ∈ exterior L)

lemma part_eq (L : ℕ) (u : List (Letter (2*L))) : part L u = u.filter (partP L) := rfl

/-- Exterior traces between two cuts of w are exterior traces between two
cuts of d at the same times, and conversely. -/
lemma trace_transfer {L : ℕ} [NeZero L] {w d : Time → List (Letter (2*L))} {r : Time}
    (hw : ∀ s t, s ≤ t → t ≤ r → w s <+: w t) (hd : ∀ s t, s ≤ t → d s <+: d t)
    (hpart : ∀ T, T ≤ r → part L (w T) = part L (d T))
    (cw : ∀ a ∈ w r, isCell a.2) (cd : ∀ T, ∀ a ∈ d T, isCell a.2)
    {a b : Time} (hab : a ≤ b) (hbr : b ≤ r) {i j : ℕ} (hij : i ≤ j)
    (hi : cut w a i) (hj : cut w b j) :
    ∃ i' j', i' ≤ j' ∧ cut d a i' ∧ cut d b j' ∧
      ∀ (x y q : ℤ) (V : Set ℤ), V ⊆ exterior L →
        (traceRing (((w b).take j).drop i) x y q V ↔
          traceRing (((d b).take j').drop i') x y q V) := by
  obtain ⟨i', j', hij', hi', hj', hf⟩ := cut_match (partP L) hw hd
    (fun T hT => by rw [← part_eq, ← part_eq]; exact hpart T hT) hab hbr hij hi hj
  refine ⟨i', j', hij', hi', hj', fun x y q V hV => ?_⟩
  have cwb : ∀ c ∈ ((w b).take j).drop i, isCell c.2 := fun c hc =>
    cw c ((hw b r hbr le_rfl).subset (List.mem_of_mem_take (List.mem_of_mem_drop hc)))
  have cdb : ∀ c ∈ ((d b).take j').drop i', isCell c.2 := fun c hc =>
    cd b c (List.mem_of_mem_take (List.mem_of_mem_drop hc))
  rw [part_trace _ cwb hV, part_trace _ cdb hV, part_eq, part_eq, hf]

end TetrominoDeposition.Ring.Exterior
