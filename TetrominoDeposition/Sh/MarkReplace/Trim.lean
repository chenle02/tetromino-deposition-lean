/-
Le Chen. P:sh-chord A3, Chapter 20. Apply the range bound to one maximizing piece of length
T+2d. At the cut 2d the displacement is measured relative to νT. Adapted from Cell/OnePiece
and FilmTrim.
-/
module

public import TetrominoDeposition.Sh.MarkReplace.Extension

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link.MarkReplace

open Graphical Cell
open Cell.Chord (piecePay pay_add optimalPieces recordScore relativeSite)

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} {H : Cell.Chord.TailParameters}
  {t s u d l T : Time} {x y z k : ℤ} {i j : ℕ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V θ ξ B C L R ν Z A U Y o κ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g z₀ : Film}

lemma winner_reward (hf : readyFilm f) (T : Time) (w : ℝ) :
    ∃ x k, k ∈ weightsAt (frames f) f.val.2 0 T x 0 ∧
      piecePay w x 0 k = filmScore T w f := by
  obtain ⟨x,hx⟩ := cross_start hf T w
  obtain ⟨q,hq,hp⟩ := (cross_early hf).mp hx
  obtain ⟨k,hk,cs,h⟩ := optimal_weight (s:=0) hf.1 bot_le
    (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le hq))
  rw [hk,WithBot.coe_le_coe] at hq
  refine ⟨x,k,⟨cs,h⟩,le_antisymm
    (cross_score hf ((cross_early hf).mpr ⟨k,hk.ge,rfl⟩)) ?_⟩
  rw [hp]
  exact add_le_add_left (Int.cast_le.mpr hq) _

lemma junction_position
    (hu : markControl (frames f) f.val.2 v o a w ν C A R h D Z T T 1)
    (hk : k ∈ weightsAt (frames f) f.val.2 0 T x 0)
    (he : piecePay (o+w) x 0 k = filmScore T (o+w) f)
    (ht : t ≤ T) (hi : y ∈ weightsAt (frames f) f.val.2 0 t x z)
    (hj : k-y ∈ weightsAt (frames f) f.val.2 t T z 0) :
    |relativeSite T ν t z| ≤ R^4*Z := by
  let X := fun i : ℕ => if i = 0 then x else 0
  have ho : optimalPieces (frames f) f.val.2 (o+w) T T 1 X (fun _ => k) := by
    refine ⟨rfl,?_,?_⟩
    · intro i h'
      obtain rfl : i = 0 := by omega
      simpa [X] using hk
    · simpa [X,filmScore,tape,recordScore,frames] using he
  obtain ⟨_,_,hb⟩ := hu _ _ ho
  have h₁ := (hb 0 (by decide)).2.1
  simp only [Nat.cast_zero,zero_mul,zero_add,Nat.cast_one,one_mul] at h₁
  exact h₁ _ ⟨t,⟨bot_le,ht⟩,z,y,hi,k-y,hj,by omega,by simp⟩

def initialCap (f : Film) (t : Time) (w b V R Z : ℝ) :=
  ∀ z : ℤ, |(z:ℝ)-b| ≤ R^4*Z →
    lineScore (frames f) f.val.2 z (initialWindow t) .output w ≤ V

lemma trim_film (hf : readyFilm f) (hg : readyFilm (late (d+d) f))
    (hu : markControl (frames f) f.val.2 v o a w ν C A R h D Z
      (T+(d+d)) (T+(d+d)) 1)
    (he : initialCap f (d+d) (o+w) (ν*T) (2*(d:ℝ)*v w+e) R Z) :
    trimBound f T d (o+w) (v w) e := by
  obtain ⟨x,k,hk,hp⟩ := winner_reward hf (T+(d+d)) (o+w)
  obtain ⟨cs,hcs⟩ := hk
  obtain ⟨z,l,b,i,j,hj,hi,_,rfl⟩ := cut_route bot_le (le_add_self : d+d ≤ T+(d+d)) hcs
  have h₁ := junction_position hu ⟨cs,hcs⟩ hp le_add_self (y:=i) (z:=z) ⟨b,hi⟩
    (by rw [add_sub_cancel_left]; exact ⟨l,hj⟩)
  have h₂ : |(z:ℝ)-ν*T| ≤ R^4*Z := by
    simpa [relativeSite] using h₁
  have h₃ : piecePay (o+w) x z i ≤ 2*(d:ℝ)*v w+e :=
    (leg.to_output (v:=initialWindow (d+d)) (x:=x) (y:=z) (u:=o+w)
      (p:=piecePay (o+w) x z i) (b:=f.val.2) ⟨i,best_weight hf.1 bot_le ⟨b,hi⟩,rfl⟩
        hf.1 hf.2).trans (he z h₂)
  have h₄ : crossed (excerpt (d+d) T f) T z 0 (o+w) (piecePay (o+w) z 0 j) := by
    apply (cross_iff hf).mpr
    rw [add_comm (d+d) T]
    exact ⟨j,best_weight hf.1 le_add_self ⟨l,hj⟩,rfl⟩
  have h₅ := cross_score hg h₄
  rw [pay_add (o+w) x z] at hp
  unfold trimBound
  linarith only [hp,h₃,h₅]

end TetrominoDeposition.Sh.Link.MarkReplace
