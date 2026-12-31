/- Le Chen. Split a winning path at an actual site just outside the real radius. -/
module

public import TetrominoDeposition.Sh.Slab.Time
public import TetrominoDeposition.Endgame.LocalBoundary

@[expose] public section
noncomputable section

set_option autoImplicit false
open MeasureTheory Set Function
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Slab
open Graphical Cell Endgame

variable {n : Counts} {b : Bits} {s t u : Time} {x y z q : ℤ} {cs : List ℤ}
  {ρ v r : ℝ} {X : Profile ℝ} {k : Cut}

/-- Walk along a prefix until its running sum first leaves the radius. -/
lemma outside (l : List ℤ) (hs : ∀ j ∈ l, -1 ≤ j ∧ j ≤ (1 : ℤ))
    (u : ℤ) (hu : |(u:ℝ)| ≤ r) (h : r < |((u + l.sum : ℤ):ℝ)|) :
    ∃ a d, l = a ++ d ∧ r < |((u + a.sum : ℤ):ℝ)| ∧ |((u + a.sum : ℤ):ℝ)| ≤ r + 1 := by
  induction l generalizing u with
  | nil => simp only [List.sum_nil,add_zero] at h; exact (h.not_ge hu).elim
  | cons j l ih =>
    rw [List.sum_cons,← add_assoc] at h
    by_cases hj : |((u+j : ℤ):ℝ)| ≤ r
    · obtain ⟨a,d,he,hl,hr⟩ := ih (fun i hi => hs i (List.mem_cons_of_mem j hi)) (u+j) hj h
      exact ⟨j::a,d,by rw [he,List.cons_append],by rwa [List.sum_cons,← add_assoc],
        by rwa [List.sum_cons,← add_assoc]⟩
    · have hj' : |(j:ℝ)| ≤ 1 := by
        rw [abs_le]
        exact_mod_cast hs j (List.mem_cons_self ..)
      refine ⟨[j],l,rfl,?_⟩
      simp only [List.sum_singleton]
      refine ⟨lt_of_not_ge hj,?_⟩
      rw [Int.cast_add]
      exact (abs_add_le _ _).trans (add_le_add hu hj')

lemma exit_cut (hp : Route n (marks b) 0 y (Ioc 0 s) cs x q)
    (hr : 0 ≤ r) (hout : ¬ Near .path y r cs x) :
    ∃ a d, cs = a ++ d ∧ r < distance (y + a.sum) y ∧ distance (y + a.sum) y ≤ r + 1 := by
  simp only [Near,Within,not_forall,not_le] at hout
  obtain ⟨l,m,he,hl⟩ := hout
  have hd : r < |((0 + l.sum : ℤ):ℝ)| := by simpa [distance] using hl
  obtain ⟨a,d,ha,h₁,h₂⟩ := outside l (fun j hj => steps_small hp j
    (by rw [he]; exact List.mem_append_left _ hj)) 0 (by simpa using hr) hd
  exact ⟨a,d ++ m,by rw [he,ha,List.append_assoc],by simpa [distance] using h₁,
    by simpa [distance] using h₂⟩

theorem exitSite : ExitSite := by
  intro ρ _ n hn b X s y r hr he
  obtain ⟨cs,x,_,⟨⟨q,hq⟩,rfl⟩,hout,hwin⟩ := he
  obtain ⟨a,d,ha,h₁,h₂⟩ := exit_cut hq hr hout
  obtain ⟨τ,l,k,hτ,hl,hk,_⟩ := prefix_time hq a d ha
  let z := y + a.sum
  have hne : best ρ n b τ s z y ≠ ⊥ := by
    intro h
    exact Set.notMem_empty _ ((best_bot.mp h) ▸
      (show reward ρ a ∈ valuesAt ρ n b τ s z y from ⟨a,⟨l,hl⟩,rfl⟩))
  obtain ⟨v,hv,cs',hm⟩ := optimal hn hτ hne
  refine ⟨z,τ,v,hτ,h₁,h₂,hv,le_antisymm ?_ ?_⟩
  · have hu := (best_coe hn hτ).mp hv
    have hle : reward ρ a ≤ v := hu.2 ⟨a,⟨l,hl⟩,rfl⟩
    have hlow : X x + reward ρ d ≤ run ρ n b 0 X τ z :=
      (run_max hn X).2 ⟨x,_,d,⟨⟨k,hk⟩,rfl⟩,rfl⟩
    rw [hwin,ha,reward_append,add_comm (reward ρ a),← add_assoc]
    exact add_le_add hlow hle
  · rw [run_cut hn (show 0 ≤ τ from bot_le) hτ]
    exact (run_max hn _).2 ⟨z,v,cs',hm,rfl⟩

end TetrominoDeposition.Sh.Slab
