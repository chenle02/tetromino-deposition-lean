/-
Le Chen. Unit (iii) AffineTails: adjacent boundary-value sums and label/boundary
closeness for the piece list of a `PC` decomposition. Converts per-piece `w`
displacement sums into an adjacent-difference bound on boundary integers.
-/
module

public import TetrominoDeposition.Speed.AffineTails.PieceDecomp
public import TetrominoDeposition.Speed.AffineTails.JumpBounds

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

lemma PC.head_spec {n : Counts} {b : Marks} {BoxAt : Time → ℤ → Finset ℤ}
    {a t : Time} {x y q : ℤ} {p : Piece} {ps : List Piece}
    (h : PC (n := n) (b := b) BoxAt a t x y q (p :: ps)) : p.y = y ∧ p.t1 = t := by
  cases h with
  | single => exact ⟨rfl, rfl⟩
  | cons => exact ⟨rfl, rfl⟩

lemma sum_abs_wP_nonneg (ν : ℝ) (ps : List Piece) :
    (0 : ℝ) ≤ List.sum (List.map (fun p => |wP ν p|) ps) := by
  apply List.sum_nonneg
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  exact abs_nonneg _

def uInt (shAt : Time → ℤ) (p : Piece) : ℤ := p.y + shAt p.t1

lemma PC.jRealSum_uInt_le {n : Counts} {b : Marks} {BoxAt : Time → ℤ → Finset ℤ}
    {shAt : Time → ℤ} {ν : ℝ} (hsh : ∀ t, |(shAt t : ℝ) - ν * (t : ℝ)| ≤ 1)
    {a t : Time} {x y q : ℤ} {ps : List Piece} (h : PC (n := n) (b := b) BoxAt a t x y q ps) :
    jRealSum (List.map (uInt shAt) ps) ≤
      List.sum (List.map (fun p => |wP ν p|) ps) + 2 * ((ps.length : ℕ) : ℝ) := by
  have hsh' : ∀ t : Time, -(1 : ℝ) ≤ (shAt t : ℝ) - ν * (t : ℝ) ∧
      (shAt t : ℝ) - ν * (t : ℝ) ≤ 1 := fun t => abs_le.mp (hsh t)
  induction h with
  | @single t x y q i hat hyJ hp =>
      have hz : jRealSum (List.map (uInt shAt) [(⟨a, t, x, y, q, i, BoxAt t i⟩ : Piece)]) = 0 :=
        jRealSum_zero_len_le_one (by simp)
      rw [hz]
      have h1 := sum_abs_wP_nonneg ν [(⟨a, t, x, y, q, i, BoxAt t i⟩ : Piece)]
      simp only [List.map_singleton, List.sum_singleton, List.length_singleton, Nat.cast_one] at *
      nlinarith
  | @cons c t x y q ps z q1 q2 i hac hct hp hp1 hp2 hq hyJ hprev ih =>
      cases ps with
      | nil =>
          have hz : jRealSum (List.map (uInt shAt) [(⟨c, t, z, y, q2, i, BoxAt t i⟩ : Piece)]) = 0 :=
            jRealSum_zero_len_le_one (by simp)
          rw [hz]
          have h1 := sum_abs_wP_nonneg ν [(⟨c, t, z, y, q2, i, BoxAt t i⟩ : Piece)]
          simp only [List.map_singleton, List.sum_singleton, List.length_singleton, Nat.cast_one] at *
          nlinarith
      | cons p1 tail =>
          have hhead : p1.y = z ∧ p1.t1 = c := PC.head_spec hprev
          simp only [List.map_cons, List.sum_cons] at ih ⊢
          rw [jRealSum_cons2]
          have hu1 : uInt shAt p1 = z + shAt c := by
            unfold uInt
            rw [hhead.1, hhead.2]
          have huR : uInt shAt (⟨c, t, z, y, q2, i, BoxAt t i⟩ : Piece) = y + shAt t := rfl
          have hstep : |((uInt shAt p1 : ℤ) : ℝ) - ((uInt shAt (⟨c, t, z, y, q2, i, BoxAt t i⟩ : Piece) : ℤ) : ℝ)| ≤
              |wP ν (⟨c, t, z, y, q2, i, BoxAt t i⟩ : Piece)| + 2 := by
            rw [hu1, huR]
            have he : (((z + shAt c : ℤ) : ℝ)) - ((y + shAt t : ℤ) : ℝ) =
                wP ν (⟨c, t, z, y, q2, i, BoxAt t i⟩ : Piece) + ((shAt c : ℝ) - ν * (c : ℝ)) - ((shAt t : ℝ) - ν * (t : ℝ)) := by
              have hwv : wP ν (⟨c, t, z, y, q2, i, BoxAt t i⟩ : Piece) = (z : ℝ) - (y : ℝ) - ν * ((t : ℝ) - (c : ℝ)) := rfl
              rw [hwv]
              push_cast
              ring
            rw [he, abs_le]
            have h1 := hsh' c
            have h2 := hsh' t
            have hw1 := neg_abs_le (wP ν (⟨c, t, z, y, q2, i, BoxAt t i⟩ : Piece))
            have hw2 := le_abs_self (wP ν (⟨c, t, z, y, q2, i, BoxAt t i⟩ : Piece))
            constructor <;> linarith
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
          nlinarith [hstep, ih]

lemma forall₂_map_of_forall_mem {α β γ : Type*} {R : β → γ → Prop}
    (f : α → β) (g : α → γ) (l : List α)
    (h : ∀ p ∈ l, R (f p) (g p)) : List.Forall₂ R (List.map f l) (List.map g l) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons a l ih =>
      rw [List.map_cons, List.map_cons, List.forall₂_cons]
      exact ⟨h a (by simp), ih (fun p hp => h p (by simp [hp]))⟩

end AffineTails
end TetrominoDeposition.Speed
