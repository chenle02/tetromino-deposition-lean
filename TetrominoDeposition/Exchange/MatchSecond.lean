/-
Le Chen. The second pass. `uses_all` works in a box larger than the hole, so its range
bound depends on D and cannot keep the path in the hole. Once the outer parts are compared
with the lines, the offsets cancel, and the part between the second and the third strip has a
cost bound that is independent of D. Test 1 for the clocks before the additions, at the scale
of the lines, then bounds its range and motion. Book, Chapter 16, E:tt-use to E:tt-wrong ("The
central part") and the order of choices after E:tt-reconstruct.
-/
module

public import TetrominoDeposition.Exchange.MatchReconstruct
public import TetrominoDeposition.Exchange.MatchAll

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange.Match

open Cell (AxisZ)
open Shells Shells.Variables

variable {X Y : AxisZ} {o : ZeroOption} {p : History} {t₀ t₁ : Fin 4 → ℝ}

/-- The cost of the central part from those of the other eight. All offsets but pl and ql
cancel. -/
lemma central_cost {V m κ pk qk pl ql s₁ s₂ s₃ s₄ e ε x B u₀ b₁ j₁ b₂ τ b₃ j₂ b₄ u₁ : ℝ}
    (hx : 0 ≤ x*B) (hV : V = u₀+b₁+j₁+b₂+τ+b₃+j₂+b₄+u₁)
    (h : V ≤ m - (s₁+s₂+s₃+s₄-1)*B)
    (h0 : m - κ + (pk + x - ε)*B ≤ u₀) (h1 : (-s₁ + -pk - e)*B ≤ b₁) (hj : -(ε*B) ≤ j₁)
    (h2 : (-s₂ + pl - e)*B ≤ b₂) (h3 : (-s₃ + ql - e)*B ≤ b₃) (hj' : -(ε*B) ≤ j₂)
    (h4 : (-s₄ + -qk - e)*B ≤ b₄) (h5 : κ + (qk - ε)*B ≤ u₁) :
    τ ≤ (1 - pl - ql + 4*e + 4*ε)*B := by
  linarith

/-- The central part of a path of large saving is controlled at the scale K, A, L, which
does not involve D. Its range holds on all its layers, seen from p. -/
theorem second_pass (hY : Cutting Y) (hp : p.Valid Y o) (h01 : ∀ j, t₀ j ≤ t₁ j)
    (hlt : ∀ j k, j < k → t₁ j < t₀ k) (h0 : ∀ j, p.On o (before (t₀ j)))
    (h1 : ∀ j, p.On o (after (t₁ j)))
    {g m κ pk qk pl ql e ε x v B ρ W K A L δ η : ℝ} {σ : Fin 4 → ℝ} (hx : 0 ≤ x) (hB : 0 ≤ B)
    (hV : p.cost v - g ≤ m - (∑ j, σ j - 1)*B)
    (hu : m - κ + (pk + x - ε)*B ≤ (p.restrict p.first (before (t₀ 0))).cost v - g)
    (hw : κ + (qk - ε)*B ≤ (p.restrict (after (t₁ 3)) p.last).cost v)
    (r₁ : (-σ 0 + -pk - e)*B ≤ (p.restrict (before (t₀ 0)) (after (t₁ 0))).cost v)
    (r₂ : (-σ 1 + pl - e)*B ≤ (p.restrict (before (t₀ 1)) (after (t₁ 1))).cost v)
    (r₃ : (-σ 2 + ql - e)*B ≤ (p.restrict (before (t₀ 2)) (after (t₁ 2))).cost v)
    (r₄ : (-σ 3 + -qk - e)*B ≤ (p.restrict (before (t₀ 3)) (after (t₁ 3))).cost v)
    (j₁ : -(ε*B) ≤ (p.restrict (after (t₁ 0)) (before (t₀ 1))).cost v)
    (j₂ : -(ε*B) ≤ (p.restrict (after (t₁ 2)) (before (t₀ 3))).cost v)
    (hA : 1 - pl - ql + 4*e + 4*ε ≤ A) (hT : BoundedPaths X o v ρ W B 8 K A L δ η)
    (hs : SeesSame Y X p (after (t₁ 1)) (before (t₀ 2)))
    (n₁ : |t₁ 1| ≤ 8*ρ) (n₂ : |t₀ 2| ≤ 8*ρ) (hK : |(p.site (after (t₁ 1)):ℝ)| ≤ K*W) :
    let q := p.restrict (after (t₁ 1)) (before (t₀ 2))
    Endpoints X o (after (t₁ 1)) (before (t₀ 2)) (p.site (after (t₁ 1)))
      (p.site (before (t₀ 2))) q ∧
      Controlled q o v (8*ρ) (L*W) (L*B) (δ*ρ) (η*W) ∧
      ∀ d, IsLayer o d → after (t₁ 1) ≤ d → d ≤ before (t₀ 2) → |(p.site d:ℝ)| ≤ L*W := by
  intro q
  have hab : after (t₁ 1) ≤ before (t₀ 2) :=
    PassageAgreement.after_le_before.mpr (hlt 1 2 (by decide))
  have hq := portion_any hY hp (h1 1) (h0 2) hab hs
  have hc : q.cost v ≤ (1 - pl - ql + 4*e + 4*ε)*B := by
    have hf := four_parts hY hp h01 hlt h0 h1 v
    rw [Fin.sum_univ_four] at hV
    exact central_cost (V := p.cost v - g)
      (u₀ := (p.restrict p.first (before (t₀ 0))).cost v - g) (mul_nonneg hx hB)
      (by rw [hf]; ring) hV hu r₁ j₁ r₂ r₃ j₂ r₄ hw
  have hC := (hT q hq.1.1 (by rw [hq.1.2.1]; exact n₁) (by rw [hq.1.2.2]; exact n₂)
    (.inl (by rw [hq.2.1]; exact hK))).2.2 (hc.trans (mul_le_mul_of_nonneg_right hA hB))
  refine ⟨hq,hC,fun d hd h2 h3 => ?_⟩
  have hn : nearTime (8*ρ) d := by
    have g1 := Prod.Lex.monotone_fst _ _ h2
    have g2 := Prod.Lex.monotone_fst _ _ h3
    exact abs_le.mpr ⟨(abs_le.mp n₁).1.trans g1,g2.trans (abs_le.mp n₂).2⟩
  have h4 := hC.1 d ⟨hd,by rw [hq.1.2.1]; exact h2,by rw [hq.1.2.2]; exact h3⟩ hn
  rwa [show q.site d = p.site d from cut_site hY hp (h1 1) (h0 2) ⟨h2,h3⟩] at h4

end TetrominoDeposition.Exchange.Match
