/-
Le Chen. Finite representatives for a growing spatial window. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Orbit
public import TetrominoDeposition.Shells.Variables.Scales

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (Tag Copies)
open scoped Classical

variable {v : ℝ → ℝ} {S : Scales} {D : ℝ}

lemma width_mono (h : S.Physical v) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    width S.B s ≤ width S.B t := by
  exact pow_le_pow_left₀ (h.pos s hs).le (h.mono hs (hs.trans_le hst) hst) _

/-- The kth spatial window reaches as far as the kth larger cylinder at D=1.
The central unit shell starts with radius 1. -/
def reach (S : Scales) (I : Band) (k : ℕ) := S.W (radius (I.2+k))

abbrev Signature (k : ℕ) := Fin (k+1) → Bool

def signature (I : Band) (k : ℕ) (L : List ℕ) : Signature k :=
  fun i => source (fun l => I.2+i.val ≤ l) L true

def representative (I : Band) (k : ℕ) (s : Signature k) : List ℕ :=
  Classical.epsilon fun L => signature I k L = s

lemma representative_eq (I : Band) (k : ℕ) (L : List ℕ) :
    signature I k (representative I k (signature I k L)) = signature I k L :=
  Classical.epsilon_spec (p := fun R => signature I k R = signature I k L) ⟨L,rfl⟩

lemma first_cover (h : S.Physical v) (hD : 1 ≤ D) (I : Band) (k : ℕ) {p : Tag}
    (hp : |(p.1 : ℝ)| ≤ reach S I k) :
    ∃ i : Fin (k+1), covers S.B D I p = fun l => I.2 + i.val ≤ l := by
  have top : covers S.B D I p (I.2+k) := ⟨Nat.le_add_right _ _,
    hp.trans (le_mul_of_one_le_left ((abs_nonneg _).trans hp) hD)⟩
  have ex := show ∃ l, covers S.B D I p l from ⟨_,top⟩
  have hl := Nat.find_spec ex
  have hu := Nat.find_min' ex top
  refine ⟨⟨Nat.find ex - I.2, by omega⟩, ?_⟩
  funext l
  simp only [Nat.add_sub_of_le hl.1]
  exact propext ⟨Nat.find_min' ex, fun he =>
    ⟨hl.1.trans he, hl.2.trans (mul_le_mul_of_nonneg_left
      (width_mono h (radius_pos _) (radius_mono he)) (by linarith))⟩⟩

theorem agreement (h : S.Physical v) (hD : 1 ≤ D) (I : Band) (k : ℕ) (L : List ℕ)
    (z : Copies) (b : Bool) {p : Tag} (hp : |(p.1 : ℝ)| ≤ reach S I k) :
    let R := representative I k (signature I k L)
    readHalf I (side b (assign S.B D R z)) p = readHalf I (side b (assign S.B D L z)) p := by
  obtain ⟨i,hi⟩ := first_cover h hD I k hp
  have hs := congrFun (representative_eq I k L) i
  change source (fun l => I.2 + i.val ≤ l) (representative I k (signature I k L)) true =
    source (fun l => I.2 + i.val ≤ l) L true at hs
  have step (M : List ℕ) : readHalf I (side b (assign S.B D M z)) p =
      side (source (covers S.B D I p) M b) (readBand I z) p := by
    cases b
    · exact selected S.B D I M z false p
    · exact selected S.B D I M z true p
  dsimp only
  rw [step, step L, hi]
  cases b
  · rw [source_neg, source_neg _ L, hs]
  · rw [hs]

end TetrominoDeposition.Shells.Variables
