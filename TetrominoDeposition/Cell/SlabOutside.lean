/-
Le Chen. Outside the box a changed field has the launches and marks of the old field. Book,
Chapter 15.
-/
module

public import TetrominoDeposition.Cell.SlabRedraw
public import TetrominoDeposition.Cell.SlabGainTarget

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Cell.Slab

open Graphical SpatialTest BoxRedraw

variable {n n' : Counts} {B B' : Bits}

/-- Two fields whose counts at a site differ by constants just below u and at u. -/
lemma fires_shift (hn : regular n) (hn' : regular n') {i : ℤ} {u v : Time} (hvu : v < u)
    (h : ∀ e, ∃ c d : ℕ, ∀ r, v ≤ r → r ≤ u → fieldOf n B (i,e) r + c = d + fieldOf n' B' (i,e) r)
    (g : Mark) : fires n (marks B) i u g ↔ fires n' (marks B') i u g := by
  have hy := field_sites hn B
  have hy' := field_sites hn' B'
  have jump : ∀ e, (ring n i u ∧ B (i,leftLim (n i) u) = e) ↔
      (ring n' i u ∧ B' (i,leftLim (n' i) u) = e) := by
    intro e
    rw [← stream_ring hn B e, ← stream_ring hn' B' e]
    obtain ⟨c,d,hcd⟩ := h e
    have h₁ := hcd u hvu.le le_rfl
    have h₂ := left_shift (hy (i,e)).2.1 (hy' (i,e)).2.1 hvu fun r h₁ h₂ => hcd r h₁ h₂.le
    change (0 < u ∧ leftLim (fieldOf n B (i,e)) u < fieldOf n B (i,e) u) ↔
      (0 < u ∧ leftLim (fieldOf n' B' (i,e)) u < fieldOf n' B' (i,e) u)
    refine and_congr_right fun _ => ?_
    omega
  constructor
  · rintro ⟨h₁,h₂⟩
    obtain ⟨k₁,k₂⟩ := (jump _).1 ⟨h₁,rfl⟩
    exact ⟨k₁,by rw [← h₂]; simp only [marks]; rw [k₂]⟩
  · rintro ⟨h₁,h₂⟩
    obtain ⟨k₁,k₂⟩ := (jump _).2 ⟨h₁,rfl⟩
    exact ⟨k₁,by rw [← h₂]; simp only [marks]; rw [k₂]⟩

/-- The launches outside the box. -/
theorem outside_fires (hn : regular n) (hn' : regular n') {S : Set ℤ} {a e : Time} (hae : a ≤ e)
    {f : ClockField} (h : fieldOf n' B' = redraw S a e (fieldOf n B) f) {i : ℤ} {u : Time}
    (hu : ¬ (i ∈ S ∧ u ∈ Ioc a e)) (g : Mark) :
    fires n (marks B) i u g ↔ fires n' (marks B') i u g := by
  have hx := field_sites hn B
  by_cases u0 : 0 < u
  swap
  · exact ⟨fun k => absurd k.1.1 u0,fun k => absurd k.1.1 u0⟩
  by_cases hi : i ∈ S
  · by_cases hua : u ≤ a
    · refine fires_shift hn hn' u0 (fun c => ⟨0,0,fun r _ hr => ?_⟩) g
      rw [h, redraw_before hae hx _ (hr.trans hua), add_zero, zero_add]
    · have heu : e < u := by
        by_contra k
        exact hu ⟨hi,not_le.1 hua,not_lt.1 k⟩
      refine fires_shift hn hn' heu (fun c => ⟨fieldOf n B (i,c) a + (f (i,c) e - f (i,c) a),
        fieldOf n B (i,c) e,fun r hr _ => ?_⟩) g
      rw [h, redraw_on hae (hx (i,c)).1 hi, min_eq_right (hae.trans hr), min_eq_right hr,
        max_eq_right hae, max_eq_left hr]
      have := (hx (i,c)).2.1 hr
      omega
  · refine fires_shift hn hn' u0 (fun c => ⟨0,0,fun r _ _ => ?_⟩) g
    rw [h, redraw_off (hx (i,c)).1 hi, add_zero, zero_add]

end TetrominoDeposition.Cell.Slab
