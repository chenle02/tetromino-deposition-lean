/-
Le Chen. Pure Nat dyadic block cover of an integer interval [a, b): consecutive dyadic blocks
(level k, index idx) with start idx * 2^k and length 2^k, and at most two blocks of any given
level. Used for deterministic route cuts. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalModulusTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Cell.PhysicalModulus

/-- Blocks (k, idx) read left to right cover from a to b with adjacent endpoints:
each head block has start idx * 2^k and the tail covers from a + 2^k. -/
def CoverList (bs : List (ℕ × ℕ)) (a b : ℕ) : Prop :=
  match bs with
  | [] => a = b
  | p :: tl => p.2 * (2 : ℕ) ^ p.1 = a ∧ CoverList tl (a + (2 : ℕ) ^ p.1) b

/-- Number of blocks in bs at level k. -/
def countLevel (bs : List (ℕ × ℕ)) (k : ℕ) : ℕ :=
  bs.countP (fun p => decide (p.1 = k))

lemma countLevel_cons (bs : List (ℕ × ℕ)) (k kk idx : ℕ) :
    countLevel ((kk, idx) :: bs) k =
      (if kk = k then countLevel bs k + 1 else countLevel bs k) := by
  by_cases h : kk = k <;> simp [countLevel, h]

lemma countLevel_append (bs₁ bs₂ : List (ℕ × ℕ)) (k : ℕ) :
    countLevel (bs₁ ++ bs₂) k = countLevel bs₁ k + countLevel bs₂ k := by
  induction bs₁ with
  | nil => simp [countLevel]
  | cons hd tl ih =>
    obtain ⟨kk, idx⟩ := hd
    simp only [List.cons_append, countLevel_cons, ih]
    split <;> omega

lemma countLevel_map_level (bs : List (ℕ × ℕ)) (m : ℕ) :
    countLevel (bs.map (fun p => (p.1 + 1, p.2))) (m + 1) = countLevel bs m := by
  induction bs with
  | nil => simp [countLevel]
  | cons hd tl ih =>
    obtain ⟨kk, idx⟩ := hd
    simp only [List.map_cons, countLevel_cons, ih]
    by_cases h : kk = m <;> simp [h]

lemma countLevel_map_zero (bs : List (ℕ × ℕ)) :
    countLevel (bs.map (fun p => (p.1 + 1, p.2))) 0 = 0 := by
  induction bs with
  | nil => simp [countLevel]
  | cons hd tl ih =>
    obtain ⟨kk, idx⟩ := hd
    simp only [List.map_cons, countLevel_cons, ih]
    simp

lemma coverList_snoc {bs : List (ℕ × ℕ)} {a b c k idx : ℕ}
    (h : CoverList bs a b) (hs : idx * 2 ^ k = b) (he : b + 2 ^ k = c) :
    CoverList (bs ++ [(k, idx)]) a c := by
  induction bs generalizing a with
  | nil =>
    have hnil : a = b := h
    exact ⟨by change idx * 2 ^ k = a; rw [hnil]; exact hs, by change a + 2 ^ k = c; rw [hnil]; exact he⟩
  | cons hd tl ih =>
    obtain ⟨k', idx'⟩ := hd
    change idx' * 2 ^ k' = a ∧ CoverList tl (a + 2 ^ k') b at h
    exact ⟨h.1, ih h.2⟩

lemma coverList_double {bs : List (ℕ × ℕ)} {a b : ℕ}
    (h : CoverList bs a b) :
    CoverList (bs.map (fun p => (p.1 + 1, p.2))) (2 * a) (2 * b) := by
  induction bs generalizing a b with
  | nil =>
    change (2 : ℕ) * a = 2 * b
    rw [h]
  | cons hd tl ih =>
    obtain ⟨k, idx⟩ := hd
    change idx * 2 ^ k = a ∧ CoverList tl (a + 2 ^ k) b at h
    show (idx * 2 ^ (k + 1) = 2 * a) ∧
      CoverList (tl.map (fun p => (p.1 + 1, p.2))) (2 * a + 2 ^ (k + 1)) (2 * b)
    have hs1 : idx * 2 ^ (k + 1) = 2 * a := by
      calc idx * 2 ^ (k + 1) = 2 * (idx * 2 ^ k) := by rw [pow_succ]; ring
        _ = 2 * a := by rw [h.1]
    have hs2 : 2 * a + 2 ^ (k + 1) = 2 * (a + 2 ^ k) := by rw [pow_succ]; ring
    rw [hs2]
    exact ⟨hs1, ih h.2⟩

/-- Strong-induction dyadic cover: consecutive blocks, level-0 count at most b%2 + a%2,
and every positive level count at most 2. -/
lemma exists_dyadic_cover_aux (a b : ℕ) (hab : a ≤ b) :
    ∃ bs : List (ℕ × ℕ), CoverList bs a b ∧
      countLevel bs 0 ≤ b % 2 + a % 2 ∧
      ∀ k : ℕ, countLevel bs (k + 1) ≤ 2 := by
  have main : ∀ n a b : ℕ, b - a = n → a ≤ b →
      ∃ bs : List (ℕ × ℕ), CoverList bs a b ∧
        countLevel bs 0 ≤ b % 2 + a % 2 ∧
        ∀ k : ℕ, countLevel bs (k + 1) ≤ 2 := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih a b hn hab
    by_cases hzero : a = b
    · subst b
      refine ⟨[], ?_, ?_, ?_⟩
      · exact rfl
      · simp [countLevel]
      · intro k
        simp [countLevel]
    · have hlt : a < b := by omega
      by_cases hmoda : a % 2 = 1
      · have hn' : b - (a + 1) < n := by omega
        have hab' : a + 1 ≤ b := by omega
        obtain ⟨bs₁, hc₁, h0₁, hk₁⟩ := ih _ hn' (a + 1) b rfl hab'
        refine ⟨(0, a) :: bs₁, ?_, ?_, ?_⟩
        · exact ⟨by simp, by simpa using hc₁⟩
        · have hc0 : countLevel ((0, a) :: bs₁) 0 = countLevel bs₁ 0 + 1 := by
            simp [countLevel]
          rw [hc0]
          omega
        · intro k
          have hck : countLevel ((0, a) :: bs₁) (k + 1) = countLevel bs₁ (k + 1) := by
            simp [countLevel]
          rw [hck]
          exact hk₁ k
      · have hmoda0 : a % 2 = 0 := by omega
        by_cases hmodb : b % 2 = 1
        · have hn' : (b - 1) - a < n := by omega
          have hab' : a ≤ b - 1 := by omega
          obtain ⟨bs₁, hc₁, h0₁, hk₁⟩ := ih _ hn' a (b - 1) rfl hab'
          refine ⟨bs₁ ++ [(0, b - 1)], ?_, ?_, ?_⟩
          · exact coverList_snoc (k := 0) (idx := b - 1) hc₁ (by simp) (by omega)
          · have hsingle : countLevel [(0, b - 1)] 0 = 1 := by simp [countLevel]
            rw [countLevel_append, hsingle]
            omega
          · intro k
            have hsingle : countLevel [(0, b - 1)] (k + 1) = 0 := by simp [countLevel]
            rw [countLevel_append, hsingle, Nat.add_zero]
            exact hk₁ k
        · have hmodb0 : b % 2 = 0 := by omega
          have hn' : b / 2 - a / 2 < n := by omega
          have hab' : a / 2 ≤ b / 2 := by omega
          obtain ⟨bs₁, hc₁, _, hk₁⟩ := ih _ hn' (a / 2) (b / 2) rfl hab'
          refine ⟨bs₁.map (fun p => (p.1 + 1, p.2)), ?_, ?_, ?_⟩
          · have hdouble := coverList_double hc₁
            have hea : 2 * (a / 2) = a := by omega
            have heb : 2 * (b / 2) = b := by omega
            rw [hea, heb] at hdouble
            exact hdouble
          · rw [countLevel_map_zero]
            omega
          · have hk_all : ∀ m : ℕ, countLevel bs₁ m ≤ 2 := by
              intro m
              cases m with
              | zero => omega
              | succ m => exact hk₁ m
            intro k
            rw [countLevel_map_level]
            exact hk_all k
  exact main (b - a) a b rfl hab

/-- Clean uniform form: consecutive dyadic cover with at most two blocks per level. -/
lemma exists_dyadic_cover (a b : ℕ) (hab : a ≤ b) :
    ∃ bs : List (ℕ × ℕ), CoverList bs a b ∧ ∀ k : ℕ, countLevel bs k ≤ 2 := by
  obtain ⟨bs, hc, h0, hk⟩ := exists_dyadic_cover_aux a b hab
  refine ⟨bs, hc, ?_⟩
  intro k
  cases k with
  | zero => omega
  | succ k => exact hk k

end TetrominoDeposition.Cell.PhysicalModulus
