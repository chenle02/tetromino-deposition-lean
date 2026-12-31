/-
Le Chen. Positions, slab scores and their common centring. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysFinish.Trace

@[expose] public section
noncomputable section

open MeasureTheory Set
namespace TetrominoDeposition.Speed.RaysFinish
open Graphical Cell Ages

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {ν T R : ℝ}

def pieces (X : Diagram Ω) (ω : Ω) (u ν T c R : ℝ) (k : ℕ) (y : ℤ) (b : ℝ) :=
  ∃ (p : ℕ → ℤ) (q : Fin k → ℝ), p 0 = y ∧
    (∀ i ≤ k, |(p i:ℝ)-c-(i:ℝ)*T*ν| ≤ R) ∧
    (∀ i : Fin k, X.HasScore ((k-1-i.val : ℕ)*T) T u (p (i.val+1)) (p i.val) ω (q i)) ∧
    b ≤ ∑ i, q i

lemma split (hn : good (X.N ω)) (u : ℝ) (hT : 0 ≤ T) (k : ℕ)
    {y x q : ℤ} {cs : List ℤ} {c : ℝ}
    (hr : Route (X.N ω) (marks (X.B ω)) 0 y (Ioc 0 (X.physical (k*T))) cs x q)
    (hw : around X ω ν (k*T) c R y x q cs) :
    pieces X ω u ν T c R k y (X.d*q-X.drift*(k*T)+u*((x:ℝ)-y)) := by
  induction k generalizing y cs q c with
  | zero =>
    have hy := tube_end (by positivity) hr hw
    cases hr with
    | stop =>
      refine ⟨fun _ => x, Fin.elim0, rfl, ?_, fun i => i.elim0, by simp⟩
      intro i hi
      simpa [Nat.eq_zero_of_le_zero hi] using hy
    | step hu _ _ _ _ _ => simp [Diagram.physical] at hu
  | succ k ih =>
    have hy := tube_end (by positivity) hr hw
    rw [Nat.cast_succ,add_mul,one_mul] at hr hw
    obtain ⟨z,a,e,b,he,hc,hb,hle⟩ := tube_step (by positivity) hT hr hw u hn
    obtain ⟨p,w,hp,hz,hq,hs⟩ := ih he hc
    let p' : ℕ → ℤ := fun i => Nat.casesOn i y p
    refine ⟨p',Fin.cons b w,rfl,?_,?_,?_⟩
    · intro i hi
      cases i with
      | zero => simpa [p'] using hy
      | succ j =>
        change |(p j:ℝ) - c - ((j+1:ℕ):ℝ)*T*ν| ≤ R
        rw [Nat.cast_succ,show (p j:ℝ)-c-(j+1:ℝ)*T*ν =
          (p j:ℝ)-(c+T*ν)-(j:ℝ)*T*ν by ring]
        exact hz j (Nat.le_of_succ_le_succ hi)
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [p',hp] using hb
      · rw [Fin.cons_succ,Fin.val_succ,show k+1-1-(j.val+1) = k-1-j.val by omega]
        exact hq j
    · rw [Fin.sum_univ_succ,Nat.cast_succ,add_mul,one_mul]
      simp only [Fin.cons_zero,Fin.cons_succ]
      exact hle.trans (add_le_add le_rfl hs)

end TetrominoDeposition.Speed.RaysFinish
