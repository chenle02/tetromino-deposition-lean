/-
Le Chen. An optimizer in the central band avoids all discarded rows. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripReplacementExterior
public import TetrominoDeposition.Cell.StripPathGrid
public import TetrominoDeposition.Cell.AvoidFull

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripReplacement

open StripPath

variable {T a l : Time} {ν u r : ℝ} {W K j i : ℕ} {f : Film}

def bounded (T a l : Time) (u ν r : ℝ) (j i : ℕ) (f : Film) :=
  ∀ x k, optimalPieces (frames f) (marks (flags f)) u T l j x k →
    ∀ p ∈ piecePositions (frames f) (marks (flags f)) T ν a (a+l)
      (x i) (x (i+1)) (k i), |p| ≤ r

lemma stays (hf : readyFilm f) (hi : i < j) (hj : (j:Time)*l = T)
    (ha : (i:Time)*l = a) (hr : r < (K:ℝ)*W) (hb : bounded T a l u ν r j i f) :
    avoids (outside T a l ν W K) (frames f) (flags f) true T 0
      (avoidPath T u (record f)) := by
  let w := avoidPath T u (record f)
  obtain ⟨hw,hp⟩ := avoid_path_spec (X := record f) T u hf.1 hf.2
  change Route (frames f) (marks (flags f)) 0 0 (Ioc 0 T) w (0+w.sum) (w.count 0:ℤ) at hw
  obtain ⟨X,Q,h,hx,hq,hy,hd⟩ := sections hw
  have ho := grid hj.symm h hx hq hy hd hp
  have he : ((i+1:ℕ):Time)*l = a+l := by rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,ha]
  have hb' := hb _ _ ho
  rw [ha,he] at hb'
  have ht : a+l ≤ T := he ▸ (times (Nat.succ_le_iff.mpr hi) l).trans_eq hj
  refine safe hw (fun _ h₀ => (not_lt_of_ge bot_le) h₀.1.1) ?_
  intro t htime z k hu m hm hbad
  have h₁ := section_weight hbad.1.1.le htime.2 (h a (hbad.1.1.le.trans htime.2)) hu
  have h₂ := section_weight hbad.1.2 ht hu (h _ ht)
  have heq : |relativeSite T ν t m - relativeSite T ν t z| ≤ 1 := by
    rw [show relativeSite T ν t m - relativeSite T ν t z = (m:ℝ)-z by
      unfold relativeSite
      ring]
    exact_mod_cast hm
  have hm' := hb' (relativeSite T ν t m)
    ⟨t,⟨hbad.1.1.le,hbad.1.2⟩,z,Q a-k,h₁,k-Q (a+l),h₂, by omega,heq⟩
  obtain ⟨hlo,hhi⟩ := abs_le.mp hm'
  apply hbad.2
  exact ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) W]⟩

end StripReplacement

end TetrominoDeposition.Cell
