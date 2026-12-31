/-
Le Chen. Walks cut at a visit, and unit steps for one-cell words (unit 4E).
-/
module

public import TetrominoDeposition.Ring.Crossing.Target
public import TetrominoDeposition.Ring.Cut
public import TetrominoDeposition.Cell.Rule

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring.Crossing

open Graphical

variable {M : ℕ}

lemma walk_length {u : List (Letter M)} {x y q : ℤ} {zs : List ℤ} (h : Walk u x zs y q) :
    zs.length = u.length := by
  induction u generalizing x zs q with
  | nil => rw [Walk] at h; obtain ⟨rfl, -, -⟩ := h; rfl
  | cons a u ih =>
    rw [Walk] at h
    obtain ⟨z, r, v, rfl, -, hp⟩ := h
    simp [ih hp]

/-- Cut a walk at any listed visit. The first part ends at that visit and
the second part starts there. -/
lemma walk_split {u : List (Letter M)} {x y q z : ℤ} {zs P S : List ℤ}
    (h : Walk u x zs y q) (hs : x :: zs = P ++ z :: S) :
    ∃ u₁ u₂ l d₁ d₂, u = u₁ ++ u₂ ∧ Walk u₁ x l z d₁ ∧ Walk u₂ z S y d₂ ∧
      x :: l = P ++ [z] ∧ q = d₁ + d₂ := by
  induction u generalizing x zs q P with
  | nil =>
    rw [Walk] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rcases P with _ | ⟨p, P⟩
    · simp only [List.nil_append, List.cons.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact ⟨[], [], [], 0, 0, rfl, by simp [Walk], by simp [Walk], rfl, rfl⟩
    · simp at hs
  | cons a u ih =>
    rw [Walk] at h
    obtain ⟨z', r, v, rfl, he, hp⟩ := h
    rcases P with _ | ⟨p, P⟩
    · simp only [List.nil_append, List.cons.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      refine ⟨[], a :: u, [], 0, q, rfl, by simp [Walk], ?_, rfl, by ring⟩
      rw [Walk]; exact ⟨z', r, v, rfl, he, hp⟩
    · simp only [List.cons_append, List.cons.injEq] at hs
      obtain ⟨rfl, hs⟩ := hs
      obtain ⟨u₁, u₂, l, d₁, d₂, rfl, h₁, h₂, hl, hq⟩ := ih hp hs
      refine ⟨a :: u₁, u₂, z' :: l, d₁ + r, d₂, rfl, ?_, h₂, by simp [hl], by omega⟩
      rw [Walk]
      exact ⟨z', r, l, rfl, he, by rwa [add_sub_cancel_right]⟩

/-- Join two walks at a shared lift. -/
lemma walk_join {u₁ u₂ : List (Letter M)} {x y z d₁ d₂ : ℤ} {l e : List ℤ}
    (h₁ : Walk u₁ x l z d₁) (h₂ : Walk u₂ z e y d₂) : Walk (u₁ ++ u₂) x (l ++ e) y (d₁ + d₂) :=
  (walk_append_iff u₁ u₂ x (l ++ e) y (d₁ + d₂)).mpr ⟨z, l, e, d₂, d₁, h₁, h₂, rfl, by ring⟩

/-- A one-cell letter moves the lift by at most one. -/
lemma edge_step {a : Letter M} {x z r : ℤ} (hc : isCell a.2) (he : Edge a x z r) :
    |x - z| ≤ 1 := by
  obtain ⟨e, he'⟩ := hc
  obtain ⟨hf, hr, -⟩ := Cell.cell_data e
  rcases he with ⟨j, hj, -, c, hcr, rfl, -⟩ | ⟨-, rfl, -⟩
  · rw [he', hf, Finset.mem_singleton] at hj
    rw [he', hr] at hcr
    subst hj
    split_ifs at hcr <;> simp at hcr
    · rcases hcr with rfl | rfl | rfl <;> simp
    · subst hcr; simp
  · simp

/-- Adjacent lifts of a walk on one-cell letters differ by at most one. -/
lemma walk_steps {u : List (Letter M)} {x y q : ℤ} {zs : List ℤ}
    (hc : ∀ a ∈ u, isCell a.2) (h : Walk u x zs y q) :
    (x :: zs).IsChain (fun a b => |a - b| ≤ 1) := by
  induction u generalizing x zs q with
  | nil => rw [Walk] at h; obtain ⟨rfl, -, -⟩ := h; exact .singleton x
  | cons a u ih =>
    rw [Walk] at h
    obtain ⟨z, r, v, rfl, he, hp⟩ := h
    exact .cons_cons (edge_step (hc a (by simp)) he) (ih (fun b hb => hc b (by simp [hb])) hp)

end TetrominoDeposition.Ring.Crossing
