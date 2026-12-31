/-
Le Chen. The priced maximum as a greatest path value; concatenation with the outer prices and
the shift by constants. Book, Chapter 17 (the prices formed by the clocks outside an
interval).
-/
module

public import TetrominoDeposition.Ring.BlockGain.Target
public import TetrominoDeposition.Ring.OuterPrices.Target
public import TetrominoDeposition.Ring.Cut
public import TetrominoDeposition.Ring.Incoming

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring.BlockGain

open Graphical ArcGain OuterPrices

variable {M : ℕ} [NeZero M]

/-- The path values of u: input price, passage weight, output price. -/
def vals (f g : Surface M) (u : List (Letter M)) : Set ℝ :=
  {v | ∃ z y : ZMod M, ∃ q ∈ weightsAt u z y, v = g z + q + f y}

/-- Staying is always a path: the diagonal weights are nonempty. -/
lemma weights_self (u : List (Letter M)) (y : ZMod M) : (weightsAt u y y).Nonempty := by
  have h := (composition M u y).1
  rw [← Set.ne_empty_iff_nonempty, Ne, ← passage_bot_iff]
  intro hb
  rw [hb] at h
  simp at h

lemma vals_finite (f g : Surface M) (u : List (Letter M)) : (vals f g u).Finite := by
  have hv : vals f g u = ⋃ z : ZMod M, ⋃ y : ZMod M,
      (fun q : ℤ => g z + q + f y) '' weightsAt u z y := by
    ext v
    constructor
    · rintro ⟨z, y, q, hq, rfl⟩
      exact mem_iUnion.2 ⟨z, mem_iUnion.2 ⟨y, q, hq, rfl⟩⟩
    · intro hv
      obtain ⟨z, hz⟩ := mem_iUnion.1 hv
      obtain ⟨y, q, hq, rfl⟩ := mem_iUnion.1 hz
      exact ⟨z, y, q, hq, rfl⟩
  rw [hv]
  exact Set.finite_iUnion fun z => Set.finite_iUnion fun y => (weights_finite u z y).image _

/-- A level is won exactly when some path value exceeds it. -/
lemma wins_iff (f g : Surface M) (s : ℝ) (u : List (Letter M)) :
    wins none f g s u ↔ ∃ v ∈ vals f g u, s < v := by
  constructor
  · rintro ⟨x, p, hp, -, hs⟩
    obtain ⟨v', x', hw, hx'⟩ := Walk.rebase (L := M) hp (y' := ((x : ZMod M).val : ℤ))
      (by rw [Int.cast_natCast, ZMod.natCast_zmod_val])
    refine ⟨_, ⟨(p.2.1 : ZMod M), (x : ZMod M), p.2.2, ⟨v', x', hw, hx'⟩, rfl⟩, ?_⟩
    linarith
  · rintro ⟨v, ⟨z, y, q, ⟨l, z', hw, hz'⟩, rfl⟩, hs⟩
    refine ⟨(y.val : ℤ), (l, z', q), hw, trivial, ?_⟩
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val, hz']
    linarith

/-- A maximum over finitely many best weights, in `WithBot`, is the greatest
of the values c i + q. -/
lemma sup_isGreatest {ι : Type*} [Fintype ι] (c : ι → ℝ) (P : ι → WithBot ℤ)
    (W : ι → Set ℤ) (hP : ∀ i (k : ℤ), P i = ↑k ↔ IsGreatest (W i) k)
    (hbot : ∀ i, P i = ⊥ ↔ W i = ∅) (i₀ : ι) (h₀ : (W i₀).Nonempty) :
    IsGreatest {v | ∃ i, ∃ q ∈ W i, v = c i + q}
      ((Finset.univ.sup fun i => (c i : WithBot ℝ) +
        (P i).map (fun k : ℤ => (k : ℝ))).unbotD 0) := by
  set F := fun i => (c i : WithBot ℝ) + (P i).map (fun k : ℤ => (k : ℝ)) with hFdef
  have hval : ∀ i, (W i).Nonempty → ∃ k : ℤ, P i = ↑k := by
    intro i hi
    cases h : P i with
    | bot => exact absurd ((hbot i).1 h) hi.ne_empty
    | coe k => exact ⟨k, rfl⟩
  have hFk : ∀ i (k : ℤ), P i = ↑k → F i = ((c i + k : ℝ) : WithBot ℝ) := by
    intro i k hk
    simp only [hFdef, hk, WithBot.map_coe, WithBot.coe_add]
  obtain ⟨i₁, -, h₁⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ _⟩ F
  obtain ⟨k₀, hk₀⟩ := hval i₀ h₀
  have hne : F i₁ ≠ ⊥ := by
    rw [← h₁]
    refine ne_bot_of_le_ne_bot ?_ (Finset.le_sup (f := F) (Finset.mem_univ i₀))
    rw [hFk i₀ k₀ hk₀]
    exact WithBot.coe_ne_bot
  obtain ⟨k₁, hk₁⟩ : ∃ k : ℤ, P i₁ = ↑k := by
    cases h : P i₁ with
    | bot => exact absurd (by simp [hFdef, h]) hne
    | coe k => exact ⟨k, rfl⟩
  have hS : Finset.univ.sup F = ((c i₁ + k₁ : ℝ) : WithBot ℝ) := by
    rw [h₁, hFk i₁ k₁ hk₁]
  rw [hS, WithBot.unbotD_coe]
  refine ⟨⟨i₁, k₁, ((hP i₁ k₁).1 hk₁).1, rfl⟩, ?_⟩
  rintro v ⟨i, q, hq, rfl⟩
  obtain ⟨k, hk⟩ := hval i ⟨q, hq⟩
  have hqk : (q : ℝ) ≤ k := by exact_mod_cast ((hP i k).1 hk).2 hq
  have hle : ((c i + k : ℝ) : WithBot ℝ) ≤ ((c i₁ + k₁ : ℝ) : WithBot ℝ) := by
    rw [← hS, ← hFk i k hk]
    exact Finset.le_sup (f := F) (Finset.mem_univ i)
  have := WithBot.coe_le_coe.1 hle
  linarith

/-- The best score at y from the input prices g is the greatest of
g x + q over passages from x to y. -/
lemma enter_isGreatest (a : List (Letter M)) (g : Surface M) (y : ZMod M) :
    IsGreatest {v | ∃ x, ∃ q ∈ weightsAt a x y, v = g x + q} (enter a g y) := by
  unfold enter
  exact sup_isGreatest g (fun x => passage a x y) (fun x => weightsAt a x y)
    (fun x k => passage_coe_iff a x y k) (fun x => passage_bot_iff a x y) y (weights_self a y)

/-- The best score from x to the output prices f is the greatest of
f y + q over passages from x to y. -/
lemma leave_isGreatest (b : List (Letter M)) (f : Surface M) (x : ZMod M) :
    IsGreatest {v | ∃ y, ∃ q ∈ weightsAt b x y, v = f y + q} (leave b f x) := by
  have h := sup_isGreatest f (fun y => passage b x y) (fun y => weightsAt b x y)
    (fun y k => passage_coe_iff b x y k) (fun y => passage_bot_iff b x y) x (weights_self b x)
  unfold leave
  rw [show (fun z => (passage b x z).map (fun k : ℤ => (k : ℝ)) + ((f z : ℝ) : WithBot ℝ)) =
      fun z => ((f z : ℝ) : WithBot ℝ) + (passage b x z).map (fun k : ℤ => (k : ℝ)) from
    funext fun z => add_comm _ _]
  exact h

section Wide

variable {L : ℕ} [NeZero L]

/-- The priced maximum is the greatest path value. -/
theorem top_isGreatest (f g : Surface (2*L)) (u : List (Letter (2*L))) :
    IsGreatest (vals f g u) (ArcGain.top f g u) := by
  obtain ⟨q, hq⟩ := weights_self u 0
  have hne : (vals f g u).Nonempty := ⟨_, 0, 0, q, hq, rfl⟩
  have hfin := vals_finite f g u
  have hset : {s : ℝ | ¬ wins none f g s u} = upperBounds (vals f g u) := by
    ext s
    simp only [mem_ofPred_eq, wins_iff, not_exists, not_and, not_lt, mem_upperBounds]
  have htop : ArcGain.top f g u = sSup (vals f g u) := by
    unfold ArcGain.top
    rw [hset]
    exact csInf_upperBounds_eq_csSup hfin.bddAbove hne
  rw [htop]
  exact hne.isGreatest_csSup hfin

/-- Concatenation: the outer words enter the prices of the middle. -/
theorem top_append (f g : Surface (2*L)) (a m b : List (Letter (2*L))) :
    ArcGain.top f g (a ++ m ++ b) = ArcGain.top (leave b f) (enter a g) m := by
  obtain ⟨⟨z, w, qm, hqm, hT⟩, hub⟩ := top_isGreatest (leave b f) (enter a g) m
  obtain ⟨⟨x, qa, hqa, hx⟩, hEa⟩ := enter_isGreatest a g z
  obtain ⟨⟨y, qb, hqb, hy⟩, hLb⟩ := leave_isGreatest b f w
  refine (top_isGreatest f g _).unique ⟨⟨x, y, qa + (qm + qb), ?_, ?_⟩, ?_⟩
  · rw [List.append_assoc, weights_append_iff]
    exact ⟨z, qa, qm + qb, hqa, (weights_append_iff m b z y _).2 ⟨w, qm, qb, hqm, hqb, rfl⟩, rfl⟩
  · rw [hT, hx, hy]
    push_cast
    ring
  · rintro v ⟨x', y', Q, hQ, rfl⟩
    rw [List.append_assoc, weights_append_iff] at hQ
    obtain ⟨z', qa', Q2, hqa', hQ2, rfl⟩ := hQ
    obtain ⟨w', qm', qb', hqm', hqb', rfl⟩ := (weights_append_iff m b z' y' _).1 hQ2
    have h1 := (enter_isGreatest a g z').2 ⟨x', qa', hqa', rfl⟩
    have h2 := (leave_isGreatest b f w').2 ⟨y', qb', hqb', rfl⟩
    have h3 := hub ⟨z', w', qm', hqm', rfl⟩
    push_cast
    linarith

/-- Constants added to the prices add to the priced maximum. -/
theorem top_shift (f g : Surface (2*L)) (u : List (Letter (2*L))) (c c' : ℝ) :
    ArcGain.top (fun x => f x + c) (fun x => g x + c') u = ArcGain.top f g u + c + c' := by
  obtain ⟨⟨z, y, q, hq, hT⟩, hub⟩ := top_isGreatest f g u
  refine (top_isGreatest _ _ u).unique ⟨⟨z, y, q, hq, ?_⟩, ?_⟩
  · rw [hT]
    ring
  · rintro v ⟨z', y', q', hq', rfl⟩
    have := hub ⟨z', y', q', hq', rfl⟩
    dsimp only
    linarith

end Wide

end TetrominoDeposition.Ring.BlockGain
