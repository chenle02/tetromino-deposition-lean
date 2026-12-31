/-
Le Chen. Cut one route backwards into consecutive sticky slabs. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysAssembly.Interfaces
public import TetrominoDeposition.Ages.SlabCut

@[expose] public section
noncomputable section

open MeasureTheory Set
namespace TetrominoDeposition.Speed.RaysFinish
open Graphical Cell Ages

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {y x q : ℤ} {cs : List ℤ} {ν T R c t : ℝ}

def around (X : Diagram Ω) (ω : Ω) (ν t c R : ℝ) (y x q : ℤ) (cs : List ℤ) :=
  ∀ s ∈ Icc 0 t, ∀ (z : ℤ) (later earlier : List ℤ) (a b : ℤ),
    Route (X.N ω) (marks (X.B ω)) (X.physical s) y
      (Ioc (X.physical s) (X.physical t)) later z b →
    Route (X.N ω) (marks (X.B ω)) 0 z (Ioc 0 (X.physical s)) earlier x a →
    cs = later ++ earlier → q = a + b → |(z:ℝ) - c - ν*(t-s)| ≤ R

lemma tube_end (ht : 0 ≤ t)
    (hr : Route (X.N ω) (marks (X.B ω)) 0 y (Ioc 0 (X.physical t)) cs x q)
    (hw : around X ω ν t c R y x q cs) : |(y:ℝ)-c| ≤ R := by
  have h := hw t ⟨ht,le_rfl⟩ y [] cs q 0 (.stop (by simp)) hr rfl (by simp)
  simpa using h

lemma tube_step (ha : 0 ≤ t) (ht : 0 ≤ T)
    (hr : Route (X.N ω) (marks (X.B ω)) 0 y (Ioc 0 (X.physical (t+T))) cs x q)
    (hw : around X ω ν (t+T) c R y x q cs) (u : ℝ) (hn : good (X.N ω)) :
    ∃ (z a : ℤ) (e : List ℤ) (b : ℝ),
      Route (X.N ω) (marks (X.B ω)) 0 z (Ioc 0 (X.physical t)) e x a ∧
      around X ω ν t (c+T*ν) R z x a e ∧ X.HasScore t T u z y ω b ∧
      X.d*q-X.drift*(t+T)+u*((x:ℝ)-y) ≤ b+(X.d*a-X.drift*t+u*((x:ℝ)-z)) := by
  have hle : X.physical t ≤ X.physical (t+T) := by rw [X.physical_add ha ht]; exact le_self_add
  obtain ⟨z,l,e,a,d,hl,he,rfl,rfl⟩ := cut_route zero_le hle hr
  have hq := best_weight hn hle ⟨l,hl⟩
  obtain ⟨j,hj⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt
    ((WithBot.bot_lt_coe d).trans_le hq))
  rw [← hj,WithBot.coe_le_coe] at hq
  refine ⟨z,a,e,X.d*j-X.drift*T+u*((z:ℝ)-y),he,?_,⟨j,?_,rfl⟩,?_⟩
  · intro s hs w f g i k hf hg hcat hsum
    have hs' : s ≤ t+T := hs.2.trans (le_add_of_nonneg_right ht)
    have hst : X.physical s ≤ X.physical t :=
      Real.toNNReal_mono (div_le_div_of_nonneg_right hs.2 X.pos.le)
    have h := hw s ⟨hs.1,hs'⟩ w (l++f) g i (k+d) (join_route hst hle hl hf)
      hg (by simp [hcat]) (by rw [hsum,add_assoc])
    convert h using 2
    ring
  · rw [X.slab_start,X.slab_finish ha ht]
    exact hj.symm
  · push_cast
    linarith only [mul_le_mul_of_nonneg_left (Int.cast_le.mpr hq : (d:ℝ) ≤ j) X.d_pos.le]

end TetrominoDeposition.Speed.RaysFinish
