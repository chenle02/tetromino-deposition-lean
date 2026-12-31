/-
Le Chen. Count visits by one maximizing word across the division. Book, Chapter 14
L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripMarkedTarget
public import TetrominoDeposition.Cell.StripGridClosure
public import TetrominoDeposition.Cell.AvoidEvents
public import TetrominoDeposition.Cell.AvoidFull
public import TetrominoDeposition.Cell.FilmSpeed

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripMarked

lemma visits_meas (T a l : Time) (u ν : ℝ) (W : ℕ) (i : ℤ) :
    MeasurableSet (filmVisit T a l u ν W i) :=
  (frames_meas.prodMk flags_meas) (avoid_visit_meas (strip_interval T a (a+l) ν W i) T u)

lemma allowances {T s l : Time} {j n W : ℕ} {f : Film}
    {v : ℝ → ℝ} {r u ν C₀ C A R S w w₀ : ℝ}
    (hs : (n:Time)*l = s) (ht : (j:Time)*s = T) (hw : 0 < w) (hW : w ≤ W)
    (ha : 1 ≤ A) (hc : 7*C₀ ≤ C) (hf : readyFilm f)
    (hp : partitionControl (frames f) (marks (flags f)) v r u ν C₀ A R S w w₀ T l (j*n)) :
    let E := fun (i : Fin j) (k : Fin n) =>
      {x | f ∈ filmVisit T ((i.val:Time)*s+(k.val:Time)*l) l u ν W x}
    ∃ ℓ : Fin j → Fin n → ℕ, (∑ i, ∑ k, (ℓ i k:ℝ)) ≤ C*A*j*n ∧
      ∀ i, (∀ k, (E i k).Finite ∧ (E i k).ncard ≤ ℓ i k) ∧
        ∀ m : ℕ, ∀ g : Fin (m+1) → Fin n, StrictMono g →
          ∀ x : Fin (m+1) → ℤ, (∀ k, x k ∈ E i (g k)) →
            (∑ k : Fin m, (x k.succ - x k.castSucc).natAbs) ≤ 2 * ∑ k, ℓ i k := by
  intro E
  have hT : T = ((j*n:ℕ):Time)*l := by rw [Nat.cast_mul,mul_assoc,hs,ht]
  obtain ⟨hv,hq⟩ := avoid_path_spec T u (X := (frames f,flags f)) hf.1 hf.2
  have h := stripGrid (frames f) (flags f) T l j n W v r u ν C₀ A R S w w₀ _
    hw hW hT hv hq hp E
  have hbound : 7*C₀*A*j*n ≤ C*A*j*n := by gcongr
  obtain ⟨ℓ,hℓ,he⟩ := h (by
    intro i k x hx m
    have he : (m:Time)*l = (i.val:Time)*s+(k.val:Time)*l := by
      rw [show m = i.val*n+k.val from rfl,Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc,hs]
    rw [Nat.cast_add m 1,Nat.cast_one,add_mul,one_mul,he]
    exact mt (avoid_family_iff hf.1).mpr hx)
  exact ⟨ℓ,hℓ.trans hbound,he⟩

end StripMarked

end TetrominoDeposition.Cell
