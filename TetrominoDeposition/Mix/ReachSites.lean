/-
Le Chen. The reach of the search from site 0: the board of the left source does not pass a
quiet pair, so it moves by at most l sites in each window.
-/
module

public import TetrominoDeposition.Mix.GoodWindows

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix

open Graphical Cell Competition

variable {m : ℤ} {V : List Launch}

lemma left_send (p : Race) (z : Launch) : (send p z).original.left =
    match z.1 with
    | none => p.original.left
    | some i => Competition.spread p.original.left i z.2 := by
  obtain ⟨_|i,e⟩ := z <;> rfl

lemma spread_bot {Z : Board} {i c : ℤ} {e : Bool} (hc : Z c = ⊥)
    (h : e = true → (c = i-1 ∨ c = i+1) → Z i = ⊥) : Competition.spread Z i e c = ⊥ := by
  unfold Competition.spread
  split_ifs with h₁ h₂
  · subst h₁
    rw [hc]
    rfl
  · rw [hc,h h₂.1 h₂.2]
    exact max_self _
  · exact hc

/-- A quiet pair stops the board on its way to the right. -/
lemma quiet_above (hV : Quiet m V) (p : Race) (h : ∀ c, m < c → p.original.left c = ⊥) :
    ∀ c, m < c → (V.foldl send p).original.left c = ⊥ := by
  induction V generalizing p with
  | nil => exact h
  | cons z V ih =>
    refine ih (fun x hx => hV x (List.mem_cons_of_mem _ hx)) (send p z) fun c hc => ?_
    have hz := hV z List.mem_cons_self
    obtain ⟨_|i,e⟩ := z
    · exact h c hc
    · rw [left_send]
      refine spread_bot (h c hc) fun he hi => h i ?_
      have := (hz he).1
      simp only [ne_eq,Option.some.injEq] at this
      omega

/-- A quiet pair stops the board on its way to the left. -/
lemma quiet_below (hV : Quiet m V) (p : Race) (h : ∀ c, c ≤ m → p.original.left c = ⊥) :
    ∀ c, c ≤ m → (V.foldl send p).original.left c = ⊥ := by
  induction V generalizing p with
  | nil => exact h
  | cons z V ih =>
    refine ih (fun x hx => hV x (List.mem_cons_of_mem _ hx)) (send p z) fun c hc => ?_
    have hz := hV z List.mem_cons_self
    obtain ⟨_|i,e⟩ := z
    · exact h c hc
    · rw [left_send]
      refine spread_bot (h c hc) fun he hi => h i ?_
      have := (hz he).2
      simp only [ne_eq,Option.some.injEq] at this
      omega

/-- **board_reach.** The board of the left source moves by at most l sites in each window. -/
theorem board_reach : BoardReach := by
  intro l R Vs hR hq y u b
  have key : ∀ (Vs : List (List Launch)) (J : ℕ) (p : Race), J+Vs.length*l ≤ R →
      (∀ V ∈ Vs, ∀ d : ℤ, |d| ≤ R → ∃ m, d ≤ m ∧ m < d+l ∧ Quiet m V) →
      (∀ c : ℤ, (J:ℤ) < |c| → p.original.left c = ⊥) →
      ∀ c : ℤ, ((J+Vs.length*l:ℕ):ℤ) < |c| → (Vs.flatten.foldl send p).original.left c = ⊥ := by
    intro Vs
    induction Vs with
    | nil => intro J p _ _ hp c hc; exact hp c (by simpa using hc)
    | cons V Vs ih =>
      intro J p hR hq hp c hc
      have e : J+(V :: Vs).length*l = J+l+Vs.length*l := by rw [List.length_cons]; ring
      rw [e] at hR hc
      have hJ : ((J+l:ℕ):ℤ) ≤ R := by exact_mod_cast le_trans (Nat.le_add_right _ _) hR
      push_cast at hJ
      obtain ⟨m,h₁,h₂,h₃⟩ := hq V List.mem_cons_self J (by rw [abs_le]; omega)
      obtain ⟨n,h₄,h₅,h₆⟩ := hq V List.mem_cons_self (-J-l) (by rw [abs_le]; omega)
      rw [List.flatten_cons,List.foldl_append]
      refine ih (J+l) _ hR (fun W hW => hq W (List.mem_cons_of_mem _ hW)) (fun x hx => ?_) c hc
      push_cast at hx
      rcases lt_abs.1 hx with hx|hx
      · exact quiet_above h₃ p (fun a ha => hp a (lt_abs.2 (by omega))) x (by omega)
      · exact quiet_below h₆ p (fun a ha => hp a (lt_abs.2 (by omega))) x (by omega)
  intro c hc
  by_contra h
  refine hc (key Vs 0 (runPair y u b) ?_ hq (fun a ha => ?_) c ?_)
  · rw [zero_add]
    exact (Nat.mul_le_mul_right l (Nat.le_succ _)).trans hR
  · have : a ≠ 0 := by rintro rfl; simp at ha
    simp [runPair,beginRace,start,this]
  · push_cast
    omega

end TetrominoDeposition.Mix
