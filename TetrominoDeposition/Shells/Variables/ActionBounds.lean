/-
Le Chen. Joint lower and upper estimates in original units. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.MatchMargins

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {X Y : AxisZ} {S : Scales} {F : Shape} {V : ℝ → ℝ}
  {T A R v B₀ ε γ Z C u M h ρ E : ℝ} {j m N : ℕ} {I : Band} {o : ZeroOption}
  {a b : Layer} {p : History} {x y : ℤ}

/-- The same radius and assignment are used in both directions of
comparison. N can be chosen as large as needed, before choosing ρ.
An amplitude A covers both ratios of r to T by A^N. -/
structure Action (S : Scales) (F : Shape) (v ε q L : ℝ) (N j : ℕ) (X : AxisZ) : Prop where
  cut : Cutting X
  lower : ∀ T A : ℝ, L ≤ T → L ≤ A → Scope S j N T A → ∀ o,
    Below F T (decayPower S) (A^N*T) (A^N*S.W T) v ε (A^3*S.B T) X o
  upper : ∀ T A : ℝ, L ≤ T → L ≤ A → Scope S j N T A → 2*(A^3*S.B T) ≤ q*T → ∀ o,
    Above F T (A^N*T) (A^N*S.W T) (A^N*S.B T) v ε q (A^3*S.B T) X o

def speedCap (F : Shape) := min 1 (F.q/4)
lemma cap_pos (f : F.Valid S V B₀) : 0 < speedCap F :=
  lt_min zero_lt_one (div_pos f.q_pos (by norm_num))

lemma cap_small (f : F.Valid S V B₀) : 3*speedCap F ≤ F.q := by
  unfold speedCap
  linarith [min_le_right (1:ℝ) (F.q/4),f.q_pos]

lemma Box.mono {M' : ℝ} (h : Box p o M) (hh : M ≤ M') : Box p o M' :=
  fun _ hc => le_trans (h _ hc) hh

def Rates (S : Scales) (F : Shape) (T A v : ℝ) (N : ℕ) (X : AxisZ)
    (ε : ℝ) :=
  ∀ I, span I ≤ A^N*T →
    Exhibits F I v ε T (decayPower S) (A^2*S.B T) (A^(N+1)*S.W T) X

lemma assemble {D : ℝ} (s : S.Physical V) (f : F.Valid S V B₀)
    (he : 0 ≤ ε) (he' : ε ≤ 1/2) (cut : ∀ Y, RegularAxis Y → Cutting Y)
    (hr : RegularAxis X) (hd : 2*F.C+1 ≤ D) (hv : v ≤ D)
    (ht : S.t₀ ≤ T) (hb : 1 ≤ S.B T) (lin : LinearAt S F T)
    (ha : room F ≤ A) (hD : 2*D*totalCharge (decayPower S) ≤ A)
    (hN : 3 ≤ N)
    (h0 : 2*F.slope+2 ≤ A^2 * S.B T * toll T (decayPower S) 0 ^ 2)
    (h1 : 1 ≤ A^2 * S.B T * toll T (decayPower S) 0)
    (h2 : 1 ≤ speedCap F*(A^2 * S.B T * toll T (decayPower S) 0))
    (h : Rates S F T A v N X ε) (o : ZeroOption) :
    Below F T (decayPower S) (A^N*T) (A^N*S.W T) v ε (A^3*S.B T) X o ∧
    (2*(A^3*S.B T) ≤ speedCap F*T →
      Above F T (A^N*T) (A^N*S.W T) (A^N*S.B T) v ε (speedCap F) (A^3*S.B T) X o) := by
  have hA := (room_ge f).trans ha
  have hT := s.t₀_ge.trans ht
  have hp := s.t₀_pos.trans_le ht
  have hR := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=N) hA) hT
  have hE : 0 ≤ A^2*S.B T := mul_nonneg (sq_nonneg _) (zero_le_one.trans hb)
  obtain ⟨l,r⟩ := tall_margin s.decay_pos (by linarith [f.C_ge] : 2 ≤ D) hD (zero_le_one.trans hb)
  obtain ⟨L,hL,hW,hW'⟩ := fit_room f ha hN hb
  have he1 : ε ≤ 1 := by linarith
  constructor
  · intro p h₁ h₂ h₃ h₄ h₅
    exact total_lower f hT s.decay_pos he he1 hE h0 l (cut _ hr) (exhibits_low hR h)
      o p h₁ h₂ h₃ h₄ (h₅.mono (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hA (Nat.le_succ N)) (s.W_pos hp).le))
  · intro hq
    exact total_upper f hT s.decay_pos he he1 hE h1 (cap_small f) (min_le_left _ _) h2
      hd hv r hq hr (cut _ hr) (exhibits_up hR h cut s f lin hT s.decay_pos hE he' hL hW hW')

end TetrominoDeposition.Shells.Variables
