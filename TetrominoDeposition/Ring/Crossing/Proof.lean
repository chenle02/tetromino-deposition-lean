/-
Le Chen. Proof of the crossing between the two arcs (row 4, unit 4E).
Induction on the number of arc visits: cut at one exterior crossing
between marks, close the front with a return at its lower mark (it then
misses an arc) and the back with a return at its upper mark (it has
fewer arc visits). The two charges and the two prices are paid by the
displacement cost of the crossing.
-/
module

public import TetrominoDeposition.Ring.Crossing.Pieces

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring

open Graphical Confined Lift Crossing Classical

/-- Number of arc visits in a list of lifts. -/
def Crossing.arcCount (L : ℕ) (t : List ℤ) : ℕ := t.countP fun z => decide (inArcs L z)

lemma Crossing.arcCount_append (L : ℕ) (s t : List ℤ) :
    arcCount L (s ++ t) = arcCount L s + arcCount L t := List.countP_append ..

lemma Crossing.arcCount_ext {L : ℕ} {t : List ℤ} (h : ∀ z ∈ t, z ∈ exterior L) :
    arcCount L t = 0 := by
  rw [arcCount, List.countP_eq_zero]
  intro z hz
  have := h z hz
  simp only [exterior, Set.mem_ofPred_eq] at this
  simp [inArcs, this.1, this.2]

theorem crossing : CrossingStatement := by
  intro L hL B P E F v s hB hP hE hF hs hLB f g hf hg r w ⟨hw0, hpre, hcell, hcut⟩ hbox hret hwin
  have hL0 : 0 < L := by omega
  set W := w r with hW
  by_contra hcon
  -- every trace on W that misses an arc is at most the level
  have good : ∀ x zs y q, Walk W.reverse x zs y q →
      ((∀ z ∈ x :: zs, z ∉ arc L 0) ∨ (∀ z ∈ x :: zs, z ∉ arc L 1)) →
      f x + (q : ℝ) + g y ≤ v * r + s := by
    intro x zs y q hw hd
    by_contra hlt
    refine hcon ⟨x, y, q, seen x zs, ⟨zs, hw, rfl⟩, not_le.mp hlt, ?_⟩
    rcases hd with h | h
    · exact .inl (Set.disjoint_left.mpr fun z hz => h z hz)
    · exact .inr (Set.disjoint_left.mpr fun z hz => h z hz)
  have hcellr : ∀ a ∈ W.reverse, isCell a.2 := fun a ha => hcell a (List.mem_reverse.mp ha)
  have main : ∀ N : ℕ, ∀ x zs y q, Walk W.reverse x zs y q → arcCount L (x :: zs) ≤ N →
      f x + (q : ℝ) + g y ≤ v * r + s := by
    intro N
    induction N with
    | zero =>
      intro x zs y q hw hN
      refine good x zs y q hw (.inl fun z hz h0 => ?_)
      have := List.countP_eq_zero.mp (Nat.le_zero.mp hN) z hz
      simp [inArcs, h0] at this
    | succ N ih =>
      intro x zs y q hw hN
      by_cases h0 : ∃ z ∈ x :: zs, z ∈ arc L 0
      swap
      · push Not at h0; exact good x zs y q hw (.inl h0)
      by_cases h1 : ∃ z ∈ x :: zs, z ∈ arc L 1
      swap
      · push Not at h1; exact good x zs y q hw (.inr h1)
      obtain ⟨A, C, D, m₁, m₂, β, ht, hm₁, hm₂, hd, hex, hβ, hAβ, hA⟩ :=
        gap hL (walk_steps hcellr hw) h0 h1
      obtain ⟨u₁, u₂, l₁, d₁, d₂, hu, hw₁, hw₂, hl₁, hq⟩ := walk_split hw ht
      obtain ⟨u₃, u₄, l₃, d₃, d₄, rfl, hw₃, hw₄, hl₃, hq₂⟩ :=
        walk_split hw₂ (show m₁ :: (C ++ m₂ :: D) = (m₁ :: C) ++ m₂ :: D by simp)
      -- the word in three blocks
      set iLo := u₄.length with hiLo
      set iHi := (u₃ ++ u₄).length with hiHi
      have e1 := rev_split hu
      have e2 := rev_split (l := W.take iHi) (a := u₃) (b := u₄) (by rw [← e1.2])
      have hu₄ : u₄ = (W.take iLo).reverse := by
        rw [e2.2, List.take_take, min_eq_left (by simp [hiHi])]
      have hlen₃ : u₃.length = C.length + 1 := by
        rw [← walk_length hw₃]
        have := congrArg List.length hl₃; simp at this; omega
      have hn : (u₁ ++ (u₃ ++ u₄)).length = W.length := by rw [← hu, List.length_reverse]
      have hHi : iHi ≤ W.length := by simp [hiHi] at hn ⊢; omega
      have hLoHi : iLo < iHi := by simp [hiLo, hiHi]; omega
      obtain ⟨aLo, haLo, hcLo⟩ := hcut iLo (by omega)
      obtain ⟨aHi, haHi, hcHi⟩ := hcut iHi hHi
      have hab : aLo ≤ aHi := cut_le hcLo hcHi hLoHi
      have hHiW : (w aHi).take iHi = W.take iHi := take_eq hpre haHi hcHi
      -- the crossing pays the box bound
      have hbx := hbox aLo aHi hab haHi iLo iHi hLoHi.le hcLo hcHi m₁ m₂ d₃ (seen m₁ l₃)
        (fun z hz => hex z (by rw [← hl₃]; exact hz))
        ⟨l₃, by rw [Crossing.piece, hHiW, ← e2.1]; exact hw₃, rfl⟩
      simp only [Box.bound] at hbx
      -- back piece closed by a return at m₂ on top
      obtain ⟨c₂, hc₂⟩ := hm₂
      obtain ⟨zsT, qT, hwT, hqT, hexT⟩ := return_at (c := c₂) hL0 (hret _ hc₂) hw0 haLo le_rfl
        (le_trans hLoHi.le hHi) hcLo (cut_top hpre)
      rw [show m₂ - 2 * L * c₂ + 2 * L * c₂ = m₂ by ring] at hwT hexT
      rw [List.take_length] at hwT
      have hS2w : Walk W.reverse m₂ (zsT ++ D) y (qT + d₄) := by
        have := walk_join hwT hw₄
        rwa [hu₄, ← List.reverse_append, List.take_append_drop] at this
      have hS2 := ih m₂ (zsT ++ D) y (qT + d₄) hS2w (by
        have hc := hN
        rw [ht, show A ++ m₁ :: (C ++ m₂ :: D) = A ++ ((m₁ :: C ++ [m₂]) ++ D) by simp,
          arcCount_append, arcCount_append, arcCount_ext hex] at hc
        rw [show m₂ :: (zsT ++ D) = (m₂ :: zsT) ++ D by simp, arcCount_append,
          arcCount_ext hexT]
        have hApos : 0 < arcCount L A := List.countP_pos_iff.mpr (by
          obtain ⟨z, hz, h⟩ := hA; exact ⟨z, hz, by simpa using h⟩)
        omega)
      -- front piece closed by a return at m₁ below
      obtain ⟨c₁, hc₁⟩ := hm₁
      obtain ⟨zsB, qB, hwB, hqB, hexB⟩ := return_at (c := c₁) hL0 (hret _ hc₁) hw0
        (zero_le : (0 : Time) ≤ aHi) haHi (Nat.zero_le _) (cut_zero w) hcHi
      rw [show m₁ - 2 * L * c₁ + 2 * L * c₁ = m₁ by ring] at hwB hexB
      rw [List.drop_zero, hHiW] at hwB
      have hS1w : Walk W.reverse x (l₁ ++ zsB) m₁ (d₁ + qB) := by
        have := walk_join hw₁ hwB
        rwa [e1.1, ← List.reverse_append, List.take_append_drop] at this
      have hS1 := good x (l₁ ++ zsB) m₁ (d₁ + qB) hS1w (by
        have hav : ∀ z ∈ x :: (l₁ ++ zsB), z ∉ arc L β := by
          intro z hz
          rw [← List.cons_append, hl₁] at hz
          rcases List.mem_append.mp hz with h | h
          · exact hAβ z h
          · have := hexB z (List.mem_cons_of_mem _ h)
            rcases hβ with rfl | rfl; exacts [this.1, this.2]
        rcases hβ with rfl | rfl; exacts [.inl hav, .inr hav])
      -- prices and the displacement charge
      have hgm := (hg m₁).1
      have hfm := (hf m₂).1
      have hdisp : (L : ℝ) / 3 ≤ |(m₁ : ℝ) - m₂| := by
        have : (L : ℤ) ≤ 3 * |m₁ - m₂| := hd
        have h' : (L : ℝ) ≤ 3 * |(m₁ : ℝ) - m₂| := by exact_mod_cast this
        linarith
      have hcost : (L : ℝ) / (12 * B) ≤ 1 / (4 * B) * |(m₁ : ℝ) - m₂| := by
        rw [show (L : ℝ) / (12 * B) = 1 / (4 * B) * ((L : ℝ) / 3) by field_simp; ring]
        exact mul_le_mul_of_nonneg_left hdisp (by positivity)
      rw [hq, hq₂]
      push_cast at hS1 hS2 hbx hqT hqB ⊢
      nlinarith
  obtain ⟨x, p, hp, -, hlt⟩ := hwin
  exact absurd (main _ x p.1 p.2.1 p.2.2 hp le_rfl) (not_le.mpr hlt)

end TetrominoDeposition.Ring
