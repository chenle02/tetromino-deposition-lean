/-
Le Chen. The arrays of the two windows are read from the launches off the hole. The entry
array at -u reads the times before -u, the exit array at w the times from w on. So a launch
exactly at the time w lies in the hole and is read; it has to be excluded. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.Radii.Arrays
public import TetrominoDeposition.Exchange.WindowsReads

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange.Radii

open Shells Windows

variable {s t : System} {u w : ℝ} {j : ℤ}

lemma seg_same {a b : ℝ} {i : ℤ} {q : History}
    (h : ∀ x k, a ≤ x → x < b → (Launch t.axis x k ↔ Launch s.axis x k)) (hq : Seg s a b i j q) :
    ∃ p, Seg t a b i j p ∧ p.reward = q.reward := by
  have hp : Placed 0 0 (before a) (before b) s.axis t.axis := by
    intro x i e h1 h2
    rw [add_zero, sub_zero]
    exact h x (i, e) (before_iff.1 h1) (after_before.1 h2)
  obtain ⟨hq, rfl, rfl⟩ := hq
  have h1 := place_across hq hp
  rw [moveLayer_before, moveLayer_before, add_zero, add_zero] at h1
  exact ⟨_, ⟨h1, by rw [place_start]; ring, by rw [place_finish]; ring⟩, place_reward⟩

lemma arrival_le (hs : s.Admissible) (ht : t.Admissible) (hc : t.cut = s.cut)
    (hl : t.list = s.list) (hu : 0 ≤ u) (hu' : u ≤ s.cut.1) {J : Bool}
    (h : ∀ x k, x < -u → (Launch t.axis x k ↔ Launch s.axis x k)) :
    s.arrival u J j ≤ t.arrival u J j := by
  by_cases hb : s.arrival u J j = ⊥
  · rw [hb]; exact bot_le
  · obtain ⟨i, c, q, ho, hq, e⟩ := arrival_attained hs hu hu' hb
    obtain ⟨p, hp, hr⟩ := seg_same (fun x k _ hx => h x k hx) hq
    rw [e, ← hr]
    refine le_arrival ht hu (by rw [hc]; exact hu') ?_ (by rw [hc]; exact hp)
    unfold Offered at ho ⊢
    rw [hc, hl]
    exact ho

lemma exit_le (hs : s.Admissible) (ht : t.Admissible) (hc : t.cut = s.cut)
    (hh : t.hor = s.hor) (hw : -s.cut.1 ≤ w) (hw' : w ≤ s.rest)
    (h : ∀ x k, w ≤ x → (Launch t.axis x k ↔ Launch s.axis x k)) :
    s.exit w j ≤ t.exit w j := by
  have hr : t.rest = s.rest := by unfold System.rest; rw [hc, hh]
  by_cases hb : s.exit w j = ⊥
  · rw [hb]; exact bot_le
  · obtain ⟨i, q, hq, e⟩ := exit_attained hs hw hw' hb
    obtain ⟨p, hp, hr'⟩ := seg_same (fun x k hx _ => h x k hx) hq
    rw [e, ← hr']
    exact le_exit ht (by rw [hc]; exact hw) (by rw [hr]; exact hw') (by rw [hr]; exact hp)

/-- Equal launches before -u and from w on give equal signatures. -/
theorem signature_exterior {V : WindowPair} (hs : s.Admissible) (ht : t.Admissible)
    (hc : t.cut = s.cut) (hh : t.hor = s.hor) (hl : t.list = s.list) (hu : 0 ≤ V.u)
    (hu' : V.u ≤ s.cut.1) (hw : -s.cut.1 ≤ V.w) (hw' : V.w ≤ s.rest)
    (h : ∀ x k, x < -V.u ∨ V.w ≤ x → (Launch t.axis x k ↔ Launch s.axis x k)) :
    signatureOf V t = signatureOf V s := by
  have hr : t.rest = s.rest := by unfold System.rest; rw [hc, hh]
  have e1 (J : Bool) : t.arrival V.u J = s.arrival V.u J := funext fun j => le_antisymm
    (arrival_le ht hs hc.symm hl.symm hu (by rw [hc]; exact hu') fun x k hx => (h x k (.inl hx)).symm)
    (arrival_le hs ht hc hl hu hu' fun x k hx => h x k (.inl hx))
  have e2 : t.exit V.w = s.exit V.w := funext fun j => le_antisymm
    (exit_le ht hs hc.symm hh.symm (by rw [hc]; exact hw) (by rw [hr]; exact hw')
      fun x k hx => (h x k (.inr hx)).symm)
    (exit_le hs ht hc hh hw hw' fun x k hx => h x k (.inr hx))
  unfold signatureOf
  simp only [e1, e2]

end TetrominoDeposition.Exchange.Radii
