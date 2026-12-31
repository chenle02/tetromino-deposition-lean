/-
Le Chen. A uniform score estimate on any finite set of bounded diameter. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.FullBoxInterval

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {u r l H η δ ξ w V : ℝ} {N : ℕ}

lemma full_box_pair (h : LineInput.{v}) (ht : X.TestAt η u r l H)
    (hr : 0 ≤ r) (hl : 0 < l) (hH : 0 < H) (hN : 0 < N)
    (hp : X.OneSite r (u+l) (X.speed u + l*ξ) (65*(H/δ)) (3*δ))
    (hm : X.OneSite r (u-l) (X.speed u - l*ξ) (65*(H/δ)) (3*δ))
    (hb : 65*(H/δ) ≤ N*H) (a : ℝ) (F : Finset ℤ)
    (hw : ∀ i ∈ F, ∀ j ∈ F, (j:ℝ)-i ≤ N*(H/l)) :
    X.law.real {ω | ∃ y ∈ F,
      3*(N*H) < X.score a r (u+l) y ω - r*(X.speed u + l*ξ) ∨
      3*(N*H) < X.score a r (u-l) y ω - r*(X.speed u - l*ξ)} ≤
    4*((N:ℝ)+1)/(N:ℝ)^2 + 4/(N:ℝ) + 6*δ := by
  have he : ∃ i j : ℤ, (j:ℝ)-i ≤ N*(H/l) ∧ ∀ y ∈ F, y ∈ Icc i j := by
    rcases F.eq_empty_or_nonempty with hF | hF
    · refine ⟨0,0,?_,by simp [hF]⟩
      rw [sub_self]
      exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hH.le hl.le)
    · exact ⟨F.min' hF, F.max' hF, hw _ (F.min'_mem hF) _ (F.max'_mem hF),
        fun y hy => ⟨F.min'_le y hy, F.le_max' y hy⟩⟩
  obtain ⟨i,j,hij,hsub⟩ := he
  refine (measureReal_mono ?_).trans (full_box_interval h ht hr hl hH hN hp hm hb a hij)
  rintro ω ⟨y,hy,hy'⟩
  exact ⟨y,hsub y hy,hy'⟩

/-- Read either of the two tilted scores with its own linear centring. -/
lemma full_box (h : LineInput.{v}) (ht : X.TestAt η u r l H)
    (hr : 0 ≤ r) (hl : 0 < l) (hH : 0 < H) (hN : 0 < N)
    (hp : X.OneSite r (u+l) (X.speed u + l*ξ) (65*(H/δ)) (3*δ))
    (hm : X.OneSite r (u-l) (X.speed u - l*ξ) (65*(H/δ)) (3*δ))
    (hb : 65*(H/δ) ≤ N*H) (a : ℝ) (F : Finset ℤ)
    (hw : ∀ i ∈ F, ∀ j ∈ F, (j:ℝ)-i ≤ N*(H/l))
    (hs : (w = u+l ∧ V = X.speed u + l*ξ) ∨ (w = u-l ∧ V = X.speed u - l*ξ)) :
    X.law.real {ω | ∃ y ∈ F, 3*(N*H) < X.score a r w y ω - r*V} ≤
      4*((N:ℝ)+1)/(N:ℝ)^2 + 4/(N:ℝ) + 6*δ := by
  refine (measureReal_mono ?_).trans (full_box_pair h ht hr hl hH hN hp hm hb a F hw)
  rintro ω ⟨y,hy,hy'⟩
  refine ⟨y,hy,?_⟩
  rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl hy'
  · exact Or.inr hy'

end TetrominoDeposition.Ages.Diagram
