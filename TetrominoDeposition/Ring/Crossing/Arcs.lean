/-
Le Chen. Arc geometry on the integer lifts of the double ring (unit 4E).
-/
module

public import TetrominoDeposition.Ring.Crossing.Target

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring.Crossing

variable {L : ℕ} {x : ℤ}

/-- The arc radius ⌊L/16⌋ as an integer. -/
abbrev rad (L : ℕ) : ℤ := ((L/16 : ℕ) : ℤ)

lemma rad_nonneg : 0 ≤ rad L := Int.natCast_nonneg _

lemma rad_mul_le : 16 * rad L ≤ L := by
  simp only [rad]; omega

lemma arc_iff (hL : 0 < L) (k : ℤ) :
    x ∈ arc L k ↔ ∃ n : ℤ, |x - k * L - 2 * L * n| ≤ rad L := by
  have : NeZero (2*L) := ⟨by omega⟩
  have hR := rad_mul_le (L := L)
  constructor
  · intro h
    have hc := ZMod.coe_valMinAbs (((x - k*L : ℤ) : ZMod (2*L)))
    obtain ⟨n, hn⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hc
    refine ⟨n, ?_⟩
    have e : x - k*L - 2*L*n = ZMod.valMinAbs ((x - k*L : ℤ) : ZMod (2*L)) := by
      simp only [Nat.cast_mul, Nat.cast_ofNat] at hn; linarith
    rw [e]; exact h
  · rintro ⟨n, hn⟩
    show |ZMod.valMinAbs _| ≤ _
    have e : ((x - k*L : ℤ) : ZMod (2*L)) = ((x - k*L - 2*L*n : ℤ) : ZMod (2*L)) := by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]; exact ⟨-n, by push_cast; ring⟩
    rw [e, (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, ?_⟩]
    · exact hn
    · rw [abs_le] at hn
      constructor <;> push_cast <;> omega

/-- Membership of either arc: within the radius of a multiple of L, with
the parity of the multiple naming the arc. -/
lemma arc_zero_iff (hL : 0 < L) : x ∈ arc L 0 ↔ ∃ k : ℤ, Even k ∧ |x - k * L| ≤ rad L := by
  rw [arc_iff hL]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨2*n, even_two_mul n, by convert hn using 2; ring⟩
  · rintro ⟨k, ⟨n, rfl⟩, hk⟩
    exact ⟨n, by convert hk using 2; ring⟩

lemma arc_one_iff (hL : 0 < L) : x ∈ arc L 1 ↔ ∃ k : ℤ, Odd k ∧ |x - k * L| ≤ rad L := by
  rw [arc_iff hL]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨2*n+1, odd_two_mul_add_one n, by convert hn using 2; ring⟩
  · rintro ⟨k, ⟨n, rfl⟩, hk⟩
    exact ⟨n, by convert hk using 2; ring⟩

/-- Two multiples of L within twice the radius coincide. -/
lemma mult_eq (hL : 0 < L) {k k' : ℤ} (h : |x - k * L| ≤ rad L) (h' : |x - k' * L| ≤ rad L) :
    k = k' := by
  have hR := rad_mul_le (L := L)
  rw [abs_le] at h h'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · have : (k + 1) * (L : ℤ) ≤ k' * L := by
      apply mul_le_mul_of_nonneg_right (by omega) (by positivity)
    nlinarith
  · have : (k' + 1) * (L : ℤ) ≤ k * L := by
      apply mul_le_mul_of_nonneg_right (by omega) (by positivity)
    nlinarith

lemma arcs_disjoint (hL : 0 < L) (h0 : x ∈ arc L 0) (h1 : x ∈ arc L 1) : False := by
  obtain ⟨k, hk, hk'⟩ := (arc_zero_iff hL).mp h0
  obtain ⟨k', ho, ho'⟩ := (arc_one_iff hL).mp h1
  rw [mult_eq hL hk' ho'] at hk
  exact (Int.not_even_iff_odd.mpr ho) hk

lemma mem_arcs (hL : 0 < L) : (x ∈ arc L 0 ∨ x ∈ arc L 1) ↔ ∃ k : ℤ, |x - k * L| ≤ rad L := by
  rw [arc_zero_iff hL, arc_one_iff hL]
  constructor
  · rintro (⟨k, -, h⟩ | ⟨k, -, h⟩) <;> exact ⟨k, h⟩
  · rintro ⟨k, h⟩
    rcases Int.even_or_odd k with he | ho
    · exact .inl ⟨k, he, h⟩
    · exact .inr ⟨k, ho, h⟩

lemma mem_exterior (hL : 0 < L) : x ∈ exterior L ↔ ∀ k : ℤ, rad L < |x - k * L| := by
  have := mem_arcs (x := x) hL
  simp only [exterior, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h0, h1⟩ k
    by_contra hk
    exact (not_or.mpr ⟨h0, h1⟩) (this.mpr ⟨k, not_lt.mp hk⟩)
  · intro h
    refine not_or.mp fun ho => ?_
    obtain ⟨k, hk⟩ := this.mp ho
    exact absurd hk (not_le.mpr (h k))

/-- An exterior lift lies strictly inside one gap between consecutive arcs. -/
lemma exterior_band (hL : 0 < L) (h : x ∈ exterior L) :
    ∃ j : ℤ, j * L + rad L < x ∧ x < (j + 1) * L - rad L := by
  rw [mem_exterior hL] at h
  have hLz : (0 : ℤ) < L := by exact_mod_cast hL
  refine ⟨x / L, ?_, ?_⟩
  · have h1 := Int.ediv_mul_le x hLz.ne'
    have h2 := h (x / L)
    rw [abs_of_nonneg (by linarith)] at h2
    linarith
  · have h1 := Int.lt_ediv_add_one_mul_self x hLz
    have h2 := h (x / L + 1)
    rw [abs_of_neg (by linarith)] at h2
    linarith

/-- Arcs and the exterior are invariant under translation by multiples of 2L. -/
lemma arc_shift (hL : 0 < L) (k c : ℤ) : x + 2 * L * c ∈ arc L k ↔ x ∈ arc L k := by
  rw [arc_iff hL, arc_iff hL]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n - c, by convert hn using 2; ring⟩
  · rintro ⟨n, hn⟩; exact ⟨n + c, by convert hn using 2; ring⟩

lemma exterior_shift (hL : 0 < L) (c : ℤ) : x + 2 * L * c ∈ exterior L ↔ x ∈ exterior L := by
  simp only [exterior, Set.mem_ofPred_eq, arc_shift hL]

end TetrominoDeposition.Ring.Crossing
