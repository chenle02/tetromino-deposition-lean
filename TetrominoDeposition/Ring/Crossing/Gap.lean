/-
Le Chen. The gap between the arcs: a unit-step lift sequence that meets
both arcs crosses one gap between two marked lifts (unit 4E).
-/
module

public import TetrominoDeposition.Ring.Crossing.Arcs

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring.Crossing

variable {L : ℕ}

/-- Consecutive lifts differ by at most one. -/
abbrev Steps (t : List ℤ) : Prop := t.IsChain fun a b => |a - b| ≤ 1

/-- A translate of a marked lift by a multiple of 2L. -/
def markLift (L : ℕ) (z : ℤ) : Prop := ∃ c : ℤ, z - 2 * L * c ∈ marked L

/-- Some arc. -/
abbrev inArcs (L : ℕ) (z : ℤ) : Prop := z ∈ arc L 0 ∨ z ∈ arc L 1

lemma consts (hL : 6 ≤ L) :
    rad L < ((L/4 : ℕ) : ℤ) ∧ ((L/4 : ℕ) : ℤ) < ((3*L/4 : ℕ) : ℤ) ∧
      ((3*L/4 : ℕ) : ℤ) + rad L < L ∧ (L : ℤ) ≤ 3 * (((3*L/4 : ℕ) : ℤ) - ((L/4 : ℕ) : ℤ)) := by
  simp only [rad]; omega

/-- The arc of a lift near a multiple of L is read from its parity. -/
lemma near_arc (hL : 0 < L) {z k : ℤ} (hz : |z - k * L| ≤ rad L) (β : ℤ) :
    z ∈ arc L β ↔ Even (k - β) := by
  rw [arc_iff hL]
  constructor
  · rintro ⟨n, hn⟩
    have : k = β + 2 * n := mult_eq hL hz (by convert hn using 2; ring)
    exact ⟨n, by omega⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by convert hz using 2; rw [show k = β + 2 * n by omega]; ring⟩

lemma band_marks (j : ℤ) :
    markLift L (j * L + ((L/4 : ℕ) : ℤ)) ∧ markLift L (j * L + ((3*L/4 : ℕ) : ℤ)) := by
  rcases Int.even_or_odd' j with ⟨n, rfl | rfl⟩
  · refine ⟨⟨n, ?_⟩, ⟨n, ?_⟩⟩
    · rw [show 2 * n * (L : ℤ) + ((L/4 : ℕ) : ℤ) - 2 * L * n = ((L/4 : ℕ) : ℤ) by ring]; simp [marked]
    · rw [show 2 * n * (L : ℤ) + ((3*L/4 : ℕ) : ℤ) - 2 * L * n = ((3*L/4 : ℕ) : ℤ) by ring]
      simp [marked]
  · refine ⟨⟨n, ?_⟩, ⟨n, ?_⟩⟩
    · rw [show (2 * n + 1) * (L : ℤ) + ((L/4 : ℕ) : ℤ) - 2 * L * n = ((L/4 : ℕ) : ℤ) + L by ring]
      simp [marked]
    · rw [show (2 * n + 1) * (L : ℤ) + ((3*L/4 : ℕ) : ℤ) - 2 * L * n = ((3*L/4 : ℕ) : ℤ) + L by ring]
      simp [marked]

/-- Discrete intermediate values, upward: the first hit of m, with every
earlier lift below m. -/
lemma ivt_up {m : ℤ} : ∀ (l : List ℤ) (u : ℤ), Steps (u :: l) → u ≤ m →
    (∃ z ∈ u :: l, m ≤ z) → ∃ P S, u :: l = P ++ m :: S ∧ ∀ z ∈ P, z < m
  | [], u, _, hu, ⟨z, hz, hm⟩ => by
      simp only [List.mem_singleton] at hz; subst hz
      exact ⟨[], [], by simp [le_antisymm hu hm], by simp⟩
  | b :: l, u, hs, hu, ⟨z, hz, hm⟩ => by
      rcases eq_or_lt_of_le hu with rfl | hlt
      · exact ⟨[], b :: l, rfl, by simp⟩
      · have hs := List.isChain_cons_cons.mp hs
        have hb : b ≤ m := by have := hs.1; rw [abs_le] at this; omega
        have hz' : ∃ z ∈ b :: l, m ≤ z := by
          rw [List.mem_cons] at hz
          rcases hz with rfl | hz
          · omega
          · exact ⟨z, hz, hm⟩
        obtain ⟨P, S, e, hP⟩ := ivt_up l b hs.2 hb hz'
        refine ⟨u :: P, S, by rw [e]; rfl, ?_⟩
        simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨hlt, hP⟩

lemma ivt_down {m : ℤ} : ∀ (l : List ℤ) (u : ℤ), Steps (u :: l) → m ≤ u →
    (∃ z ∈ u :: l, z ≤ m) → ∃ P S, u :: l = P ++ m :: S ∧ ∀ z ∈ P, m < z
  | [], u, _, hu, ⟨z, hz, hm⟩ => by
      simp only [List.mem_singleton] at hz; subst hz
      exact ⟨[], [], by simp [le_antisymm hm hu], by simp⟩
  | b :: l, u, hs, hu, ⟨z, hz, hm⟩ => by
      rcases eq_or_lt_of_le hu with rfl | hlt
      · exact ⟨[], b :: l, rfl, by simp⟩
      · have hs := List.isChain_cons_cons.mp hs
        have hb : m ≤ b := by have := hs.1; rw [abs_le] at this; omega
        have hz' : ∃ z ∈ b :: l, z ≤ m := by
          rw [List.mem_cons] at hz
          rcases hz with rfl | hz
          · omega
          · exact ⟨z, hz, hm⟩
        obtain ⟨P, S, e, hP⟩ := ivt_down l b hs.2 hb hz'
        refine ⟨u :: P, S, by rw [e]; rfl, ?_⟩
        simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨hlt, hP⟩

/-- The first element with a property. -/
lemma exists_first (p : ℤ → Prop) : ∀ t : List ℤ, (∃ z ∈ t, p z) →
    ∃ E a t', t = E ++ a :: t' ∧ p a ∧ ∀ z ∈ E, ¬ p z
  | [], ⟨z, hz, _⟩ => by simp at hz
  | b :: t, h => by
      by_cases hb : p b
      · exact ⟨[], b, t, rfl, hb, by simp⟩
      · obtain ⟨z, hz, hpz⟩ := h
        have : ∃ z ∈ t, p z := by
          rw [List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact absurd hpz hb
          · exact ⟨z, hz, hpz⟩
        obtain ⟨E, a, t', rfl, ha, hE⟩ := exists_first p t this
        exact ⟨b :: E, a, t', rfl, ha, by
          simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨hb, hE⟩⟩

lemma mul_mono {k k' : ℤ} (h : k ≤ k') : k * (L : ℤ) ≤ k' * L :=
  mul_le_mul_of_nonneg_right h (Int.natCast_nonneg L)

/-- Upward crossing of one gap. The run starts at a lift near kL, ends at
a lift near (k+1)L, and is exterior in between. -/
lemma cross_up (hL : 6 ≤ L) {a c k : ℤ} {E : List ℤ} (hs : Steps (a :: (E ++ [c])))
    (ha : a ≤ k * L + rad L) (hc : (k + 1) * L - rad L ≤ c) :
    ∃ E₁ C E₃ m₁ m₂, E = E₁ ++ m₁ :: (C ++ m₂ :: E₃) ∧ markLift L m₁ ∧ markLift L m₂ ∧
      (L : ℤ) ≤ 3 * |m₁ - m₂| := by
  obtain ⟨h1, h2, h3, h4⟩ := consts hL
  have hk : (k + 1) * (L : ℤ) = k * L + L := by ring
  set Q : ℤ := ((L/4 : ℕ) : ℤ)
  set T : ℤ := ((3*L/4 : ℕ) : ℤ)
  set M₁ : ℤ := k * L + Q with hM₁
  set M₂ : ℤ := k * L + T with hM₂
  obtain ⟨P, S, e, hP⟩ := ivt_up (m := M₁) _ a hs (by linarith)
    ⟨c, by simp, by linarith⟩
  rcases P with _ | ⟨p, P⟩
  · simp only [List.nil_append, List.cons.injEq] at e; linarith [e.1]
  simp only [List.cons_append, List.cons.injEq] at e
  obtain ⟨rfl, e⟩ := e
  have hcS : c ∈ M₁ :: S := by
    have : c ∈ P ++ (M₁ :: S) := by rw [← e]; simp
    rcases List.mem_append.mp this with h | h
    · have := hP c (by simp [h]); linarith
    · exact h
  have hs' : Steps (M₁ :: S) := by
    apply hs.suffix; rw [show a :: (E ++ [c]) = (a :: P) ++ (M₁ :: S) by rw [e]; rfl]
    exact List.suffix_append _ _
  obtain ⟨P', D, e', hP'⟩ := ivt_up (m := M₂) S _ hs' (by linarith) ⟨c, hcS, by linarith⟩
  rcases P' with _ | ⟨p', C⟩
  · simp only [List.nil_append, List.cons.injEq] at e'; linarith [e'.1]
  simp only [List.cons_append, List.cons.injEq] at e'
  obtain ⟨-, rfl⟩ := e'
  have hD : D ≠ [] := by
    rintro rfl
    have : c ∈ M₁ :: (C ++ [M₂]) := hcS
    rcases List.mem_cons.mp this with h | h
    · linarith
    rcases List.mem_append.mp h with h | h
    · have := hP' c (by simp [h]); linarith
    · simp at h; linarith
  obtain ⟨E₃, d, rfl⟩ := List.eq_nil_or_concat D |>.resolve_left hD
  have e2 : E ++ [c] = (P ++ M₁ :: (C ++ M₂ :: E₃)) ++ [d] := by rw [e]; simp
  obtain ⟨rfl, -⟩ := List.append_inj' e2 rfl
  refine ⟨P, C, E₃, _, _, rfl, (band_marks k).1, (band_marks k).2, ?_⟩
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith

lemma cross_down (hL : 6 ≤ L) {a c k : ℤ} {E : List ℤ} (hs : Steps (a :: (E ++ [c])))
    (ha : (k + 1) * L - rad L ≤ a) (hc : c ≤ k * L + rad L) :
    ∃ E₁ C E₃ m₁ m₂, E = E₁ ++ m₁ :: (C ++ m₂ :: E₃) ∧ markLift L m₁ ∧ markLift L m₂ ∧
      (L : ℤ) ≤ 3 * |m₁ - m₂| := by
  obtain ⟨h1, h2, h3, h4⟩ := consts hL
  have hk : (k + 1) * (L : ℤ) = k * L + L := by ring
  set Q : ℤ := ((L/4 : ℕ) : ℤ)
  set T : ℤ := ((3*L/4 : ℕ) : ℤ)
  set M₁ : ℤ := k * L + T with hM₁
  set M₂ : ℤ := k * L + Q with hM₂
  obtain ⟨P, S, e, hP⟩ := ivt_down (m := M₁) _ a hs (by linarith)
    ⟨c, by simp, by linarith⟩
  rcases P with _ | ⟨p, P⟩
  · simp only [List.nil_append, List.cons.injEq] at e; linarith [e.1]
  simp only [List.cons_append, List.cons.injEq] at e
  obtain ⟨rfl, e⟩ := e
  have hcS : c ∈ M₁ :: S := by
    have : c ∈ P ++ (M₁ :: S) := by rw [← e]; simp
    rcases List.mem_append.mp this with h | h
    · have := hP c (by simp [h]); linarith
    · exact h
  have hs' : Steps (M₁ :: S) := by
    apply hs.suffix; rw [show a :: (E ++ [c]) = (a :: P) ++ (M₁ :: S) by rw [e]; rfl]
    exact List.suffix_append _ _
  obtain ⟨P', D, e', hP'⟩ := ivt_down (m := M₂) S _ hs' (by linarith) ⟨c, hcS, by linarith⟩
  rcases P' with _ | ⟨p', C⟩
  · simp only [List.nil_append, List.cons.injEq] at e'; linarith [e'.1]
  simp only [List.cons_append, List.cons.injEq] at e'
  obtain ⟨-, rfl⟩ := e'
  have hD : D ≠ [] := by
    rintro rfl
    have : c ∈ M₁ :: (C ++ [M₂]) := hcS
    rcases List.mem_cons.mp this with h | h
    · linarith
    rcases List.mem_append.mp h with h | h
    · have := hP' c (by simp [h]); linarith
    · simp at h; linarith
  obtain ⟨E₃, d, rfl⟩ := List.eq_nil_or_concat D |>.resolve_left hD
  have e2 : E ++ [c] = (P ++ M₁ :: (C ++ M₂ :: E₃)) ++ [d] := by rw [e]; simp
  obtain ⟨rfl, -⟩ := List.append_inj' e2 rfl
  refine ⟨P, C, E₃, _, _, rfl, (band_marks k).2, (band_marks k).1, ?_⟩
  rw [abs_of_nonneg (by linarith)]; linarith

lemma inArcs_of_arc (hL0 : 0 < L) {z β : ℤ} (h : z ∈ arc L β) : inArcs L z := by
  obtain ⟨n, hn⟩ := (arc_iff hL0 β).mp h
  exact (mem_arcs hL0).mpr ⟨β + 2 * n, by convert hn using 2; ring⟩

/-- From a lift in an arc other than β to a lift in arc β through the
exterior: the run crosses one gap between marks. -/
lemma cross (hL : 6 ≤ L) {a c : ℤ} {E : List ℤ} {β : ℤ} (hs : Steps (a :: (E ++ [c])))
    (ha : inArcs L a) (haβ : a ∉ arc L β) (hc : c ∈ arc L β) (hE : ∀ z ∈ E, z ∈ exterior L) :
    ∃ E₁ C E₃ m₁ m₂, E = E₁ ++ m₁ :: (C ++ m₂ :: E₃) ∧ markLift L m₁ ∧ markLift L m₂ ∧
      (L : ℤ) ≤ 3 * |m₁ - m₂| := by
  have hL0 : 0 < L := by omega
  obtain ⟨h1, h2, h3, h4⟩ := consts hL
  have hR := rad_nonneg (L := L)
  have hLR : 16 * rad L ≤ L := rad_mul_le
  obtain ⟨k, hk⟩ := (mem_arcs hL0).mp ha
  have hc' : inArcs L c := inArcs_of_arc hL0 hc
  obtain ⟨k', hk'⟩ := (mem_arcs hL0).mp hc'
  have hne : k ≠ k' := by
    rintro rfl
    exact haβ ((near_arc hL0 hk β).mpr ((near_arc hL0 hk' β).mp hc))
  rw [abs_le] at hk hk'
  obtain ⟨hka, hkb⟩ := hk
  obtain ⟨hkc, hkd⟩ := hk'
  -- a lift of a multiple of L strictly between a and c would lie in E
  have hmid : ∀ j : ℤ, a ≠ j * L → c ≠ j * L → j * (L : ℤ) ∈ a :: (E ++ [c]) → False := by
    intro j h₁ h₂ hj
    rcases List.mem_cons.mp hj with h | h
    · exact h₁ h.symm
    rcases List.mem_append.mp h with h | h
    · have := (mem_exterior hL0).mp (hE _ h) j
      rw [sub_self, abs_zero] at this; linarith
    · simp at h; exact h₂ h.symm
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hkk : k' = k + 1 := by
      by_contra hk2
      have h2' : (k + 2) * (L : ℤ) ≤ k' * L := mul_mono (by omega)
      have r1 : (k + 1) * (L : ℤ) = k * L + L := by ring
      have r2 : (k + 2) * (L : ℤ) = k * L + 2 * L := by ring
      obtain ⟨P, S, e, -⟩ := ivt_up (m := (k + 1) * L) _ a hs (by linarith)
        ⟨c, by simp, by linarith⟩
      exact hmid (k + 1) (fun h => by linarith) (fun h => by linarith) (by rw [e]; simp)
    subst hkk
    exact cross_up (k := k) hL hs (by linarith) (by linarith)
  · have hkk : k = k' + 1 := by
      by_contra hk2
      have h2' : (k' + 2) * (L : ℤ) ≤ k * L := mul_mono (by omega)
      have r1 : (k' + 1) * (L : ℤ) = k' * L + L := by ring
      have r2 : (k' + 2) * (L : ℤ) = k' * L + 2 * L := by ring
      obtain ⟨P, S, e, -⟩ := ivt_down (m := (k' + 1) * L) _ a hs (by linarith)
        ⟨c, by simp, by linarith⟩
      exact hmid (k' + 1) (fun h => by linarith) (fun h => by linarith) (by rw [e]; simp)
    subst hkk
    exact cross_down (k := k') hL hs (by linarith) (by linarith)

/-- After a lift in an arc other than β, a later visit to β forces a gap
crossing; everything before the crossing misses β. -/
lemma first_cross (hL : 6 ≤ L) {β : ℤ} : ∀ (n : ℕ) (a : ℤ) (t : List ℤ), t.length < n →
    Steps (a :: t) → inArcs L a → a ∉ arc L β → (∃ z ∈ t, z ∈ arc L β) →
    ∃ A C D m₁ m₂, t = A ++ m₁ :: (C ++ m₂ :: D) ∧ markLift L m₁ ∧ markLift L m₂ ∧
      (L : ℤ) ≤ 3 * |m₁ - m₂| ∧ (∀ z ∈ m₁ :: C ++ [m₂], z ∈ exterior L) ∧
      (∀ z ∈ A, z ∉ arc L β)
  | 0, _, _, h, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, a, t, hn, hs, ha, haβ, hβ => by
      have hL0 : 0 < L := by omega
      obtain ⟨E, c, t', rfl, hc, hE⟩ := exists_first (inArcs L) t
        (by obtain ⟨z, hz, h⟩ := hβ; exact ⟨z, hz, inArcs_of_arc hL0 h⟩)
      have hEx : ∀ z ∈ E, z ∈ exterior L := fun z hz => by
        have := hE z hz; simp only [inArcs, not_or] at this
        exact ⟨this.1, this.2⟩
      have hEβ : ∀ z ∈ E, z ∉ arc L β := fun z hz hzβ => hE z hz (inArcs_of_arc hL0 hzβ)
      by_cases hcβ : c ∈ arc L β
      · have hs' : Steps (a :: (E ++ [c])) := by
          apply hs.prefix
          exact ⟨t', by simp⟩
        obtain ⟨E₁, C, E₃, m₁, m₂, rfl, hm₁, hm₂, hd⟩ := cross hL hs' ha haβ hcβ hEx
        refine ⟨E₁, C, E₃ ++ c :: t', m₁, m₂, by simp, hm₁, hm₂, hd, ?_, ?_⟩
        · intro z hz; apply hEx
          simp only [List.cons_append, List.mem_cons, List.mem_append] at hz ⊢
          tauto
        · intro z hz; exact hEβ z (by simp [hz])
      · have hs' : Steps (c :: t') := by
          apply hs.suffix
          exact ⟨a :: E, by simp⟩
        have hβ' : ∃ z ∈ t', z ∈ arc L β := by
          obtain ⟨z, hz, h⟩ := hβ
          rcases List.mem_append.mp hz with h' | h'
          · exact absurd h (hEβ z h')
          rcases List.mem_cons.mp h' with rfl | h'
          · exact absurd h hcβ
          · exact ⟨z, h', h⟩
        obtain ⟨A, C, D, m₁, m₂, rfl, hm₁, hm₂, hd, hex, hA⟩ :=
          first_cross hL n c t' (by simp at hn; omega) hs' hc hcβ hβ'
        refine ⟨E ++ c :: A, C, D, m₁, m₂, by simp, hm₁, hm₂, hd, hex, ?_⟩
        intro z hz
        rcases List.mem_append.mp hz with h | h
        · exact hEβ z h
        rcases List.mem_cons.mp h with rfl | h
        · exact hcβ
        · exact hA z h

/-- **Gap lemma.** A unit-step sequence of lifts meeting both arcs splits
as A ++ m₁ :: C ++ m₂ :: D: an exterior crossing between two marked
lifts at distance at least L/3, a front A ++ [m₁] missing one arc, and
an arc visit inside A. -/
lemma gap (hL : 6 ≤ L) {t : List ℤ} (hs : Steps t)
    (h0 : ∃ z ∈ t, z ∈ arc L 0) (h1 : ∃ z ∈ t, z ∈ arc L 1) :
    ∃ A C D m₁ m₂ β, t = A ++ m₁ :: (C ++ m₂ :: D) ∧ markLift L m₁ ∧ markLift L m₂ ∧
      (L : ℤ) ≤ 3 * |m₁ - m₂| ∧ (∀ z ∈ m₁ :: C ++ [m₂], z ∈ exterior L) ∧
      (β = 0 ∨ β = 1) ∧ (∀ z ∈ A ++ [m₁], z ∉ arc L β) ∧ (∃ z ∈ A, inArcs L z) := by
  have hL0 : 0 < L := by omega
  obtain ⟨E, a, t', rfl, ha, hE⟩ := exists_first (inArcs L) _
    (by obtain ⟨z, hz, h⟩ := h0; exact ⟨z, hz, .inl h⟩)
  have key : ∀ β : ℤ, a ∉ arc L β → (∃ z ∈ t', z ∈ arc L β) → (β = 0 ∨ β = 1) →
      ∃ A C D m₁ m₂ β, E ++ a :: t' = A ++ m₁ :: (C ++ m₂ :: D) ∧ markLift L m₁ ∧
        markLift L m₂ ∧ (L : ℤ) ≤ 3 * |m₁ - m₂| ∧ (∀ z ∈ m₁ :: C ++ [m₂], z ∈ exterior L) ∧
        (β = 0 ∨ β = 1) ∧ (∀ z ∈ A ++ [m₁], z ∉ arc L β) ∧ (∃ z ∈ A, inArcs L z) := by
    intro β haβ hβ hβ01
    obtain ⟨A, C, D, m₁, m₂, rfl, hm₁, hm₂, hd, hex, hA⟩ :=
      first_cross hL (t'.length + 1) a t' (by omega) (hs.suffix ⟨E, rfl⟩) ha haβ hβ
    refine ⟨E ++ a :: A, C, D, m₁, m₂, β, by simp, hm₁, hm₂, hd, hex, hβ01, ?_, ⟨a, by simp, ha⟩⟩
    intro z hz hzβ
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with (h | rfl | h) | rfl
    · exact hE z h (inArcs_of_arc hL0 hzβ)
    · exact haβ hzβ
    · exact hA z h hzβ
    · have := hex z (by simp); rcases hβ01 with rfl | rfl; exacts [this.1 hzβ, this.2 hzβ]
  have hβt : ∀ β : ℤ, (∃ z ∈ E ++ a :: t', z ∈ arc L β) → a ∉ arc L β →
      ∃ z ∈ t', z ∈ arc L β := by
    intro β ⟨z, hz, h⟩ haβ
    rcases List.mem_append.mp hz with h' | h'
    · exact (hE z h' (inArcs_of_arc hL0 h)).elim
    rcases List.mem_cons.mp h' with rfl | h'
    · exact absurd h haβ
    · exact ⟨z, h', h⟩
  rcases ha with ha0 | ha1
  · have hn : a ∉ arc L 1 := fun h => arcs_disjoint hL0 ha0 h
    exact key 1 hn (hβt 1 h1 hn) (.inr rfl)
  · have hn : a ∉ arc L 0 := fun h => arcs_disjoint hL0 h ha1
    exact key 0 hn (hβt 0 h0 hn) (.inl rfl)

end TetrominoDeposition.Ring.Crossing
