/-
Le Chen. Cuts, pieces of the full word and exterior returns at a lift (unit 4E).
-/
module

public import TetrominoDeposition.Ring.Crossing.Gap
public import TetrominoDeposition.Ring.Crossing.Visits

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring.Crossing

open Graphical Confined Lift

variable {L : ℕ}

/-- A reversed list split in two: the later block is a reversed drop, the
earlier block a reversed take. -/
lemma rev_split {α : Type*} {l a b : List α} (h : l.reverse = a ++ b) :
    a = (l.drop b.length).reverse ∧ b = (l.take b.length).reverse := by
  have hl : l = b.reverse ++ a.reverse := by
    rw [← List.reverse_reverse l, h, List.reverse_append]
  subst hl
  constructor
  · rw [List.drop_left' List.length_reverse, List.reverse_reverse]
  · rw [List.take_left' List.length_reverse, List.reverse_reverse]

lemma cut_zero (w : Time → List (Letter L)) : Returns.cut w 0 0 :=
  ⟨Nat.zero_le _, fun t ht => absurd ht (not_lt.mpr (zero_le : (0 : Time) ≤ t))⟩

lemma cut_top {w : Time → List (Letter L)} {r : Time}
    (hpre : ∀ a b : Time, a ≤ b → b ≤ r → w a <+: w b) : Returns.cut w r (w r).length :=
  ⟨le_rfl, fun t ht => (hpre t r ht.le le_rfl).length_le⟩

lemma take_eq {w : Time → List (Letter L)} {r a : Time} {i : ℕ}
    (hpre : ∀ a b : Time, a ≤ b → b ≤ r → w a <+: w b) (ha : a ≤ r) (hc : Returns.cut w a i) :
    (w a).take i = (w r).take i := by
  obtain ⟨t, ht⟩ := hpre a r ha le_rfl
  rw [← ht, List.take_append_of_le_length hc.1]

lemma cut_le {w : Time → List (Letter L)} {a b : Time} {i j : ℕ}
    (ha : Returns.cut w a i) (hb : Returns.cut w b j) (hij : i < j) : a ≤ b := by
  by_contra h
  have h1 := ha.2 b (not_le.mp h)
  have h2 := hb.1
  omega

/-- An exterior return at a marked lift, translated to any lift of it. -/
lemma return_at (hL : 0 < L) {r : Time} {w : Time → List (Letter (2*L))} {z c : ℤ} {v F : ℝ}
    (hR : Returns.onWord 0 r z (exterior L) v F w) (hw0 : w 0 = [])
    {a b : Time} {i j : ℕ} (hab : a ≤ b) (hb : b ≤ r) (hij : i ≤ j)
    (hca : Returns.cut w a i) (hcb : Returns.cut w b j) :
    ∃ zs q, Walk (((w b).take j).drop i).reverse (z + 2*L*c) zs (z + 2*L*c) q ∧
      v * ((b : ℝ) - a) - F ≤ (q : ℝ) ∧ ∀ y ∈ (z + 2*L*c) :: zs, y ∈ exterior L := by
  obtain ⟨q, V, hV, hq, zs, hw, rfl⟩ :=
    hR a b (zero_le : (0 : Time) ≤ a) hab hb i j (by simp [hw0]) hij hca hcb z (Set.mem_singleton z) z
      (Set.mem_singleton z)
  have hd : ((2*L*c : ℤ) : ZMod (2*L)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨c, by push_cast; ring⟩
  refine ⟨zs.map (· + 2*L*c), q, hw.shift_lift _ hd, hq, ?_⟩
  intro y hy
  simp only [List.mem_cons, List.mem_map] at hy
  rcases hy with rfl | ⟨y', hy', rfl⟩
  · exact (exterior_shift hL c).mpr (hV (by simp [seen]))
  · exact (exterior_shift hL c).mpr (hV (by simp [seen, hy']))

end TetrominoDeposition.Ring.Crossing
