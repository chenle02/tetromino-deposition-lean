/-
Le Chen. A part that leaves a tube is dear. Over many panels the omitted saving pays.
Over few panels the line hardly moves, so the displacement pays. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Hits

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Shells.Lines

/-- A line of total motion at most G moves at most G x over the fraction x of the strip. A
site at distance ρ from the line at one time and an end at distance ρ' at another time are
at distance ρ-ρ'-G x at least. -/
theorem apart {G ρ ρ' x i j f g : ℝ} (hi : ρ ≤ |i-f|) (hj : |j-g| ≤ ρ') (hl : |f-g| ≤ G*x) :
    ρ-ρ'-G*x ≤ |i-j| := by
  have h₁ := abs_sub_le i j f
  have h₂ := abs_sub_le j g f
  rw [abs_sub_comm g f] at h₂
  linarith

/-- c is the cost of the part, m the number of panels from its first to its last, less one,
b the scale of its duration and B the scale of the strip, W = B². The saving is σ in each
of the K panels, s B in all. The bound M does not depend on s. -/
theorem dear_part {c σ s B b C Δ δ β θ κ M : ℝ} {K : ℕ} {m : ℝ} (hK : 0 < (K:ℝ)) (hB : 0 < B)
    (hb : 0 < b) (hC : 0 < C) (hσ : σ*K = s*B) (hs : 0 ≤ s) (hm : 0 ≤ m)
    (low : -(κ*B) ≤ c)
    (far : m < θ*K → δ*(B*B) ≤ Δ ∧ b ≤ β*B ∧ Δ/(2*C*b)-κ*B ≤ c)
    (long : M+κ+s/K ≤ s*θ) (hβ : 0 < β) (short : M+κ+s/K ≤ δ/(2*C*β)) (hδ : 0 ≤ δ) :
    M*B ≤ c+σ*(m-1) := by
  have he : σ = s*B/K := by rw [eq_div_iff hK.ne',hσ]
  have h₀ : 0 ≤ σ := by rw [he]; positivity
  have h₁ : σ = s/K*B := by rw [he]; ring
  rcases lt_or_ge m (θ*K) with h | h
  · obtain ⟨hΔ,hbβ,hc⟩ := far h
    have h₂ : δ/(2*C*β)*B ≤ Δ/(2*C*b) := by
      rw [le_div_iff₀ (by positivity)]
      calc δ/(2*C*β)*B*(2*C*b) ≤ δ/(2*C*β)*B*(2*C*(β*B)) := by gcongr
        _ = δ*(B*B) := by field_simp
        _ ≤ Δ := hΔ
    have h₃ := mul_le_mul_of_nonneg_right short hB.le
    have h₄ := mul_nonneg h₀ hm
    linarith
  · have h₂ : σ*(θ*K) ≤ σ*m := mul_le_mul_of_nonneg_left h h₀
    have h₃ : σ*(θ*K) = s*θ*B := by rw [he]; field_simp
    have h₄ := mul_le_mul_of_nonneg_right long hB.le
    linarith

end TetrominoDeposition.Shells.Lines
