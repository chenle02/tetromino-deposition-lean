/-
Le Chen. T:sh-order, I10g, P:sh-bar-count IV.2. Book, Chapter 20. A common bound on both
sides at all comparison scales. Adapted from Shells.Variables, modules ActionBounds,
AllScales.
-/
module

public import TetrominoDeposition.Sh.UprightShellsProofWindow

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables.BarSwap

section ActionBounds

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

end ActionBounds

section AllScales

open Cell (AxisZ)
variable {X Y : AxisZ} {S : Scales} {F : Shape} {V : ℝ → ℝ}
  {T A R v B₀ ε γ Z C u M h ρ E : ℝ} {j m N : ℕ} {I : Band} {o : ZeroOption}
  {a b : Layer} {p : History} {x y : ℤ}

theorem action_of_windows (s : S.Physical V) (f : F.Valid S V B₀)
    (hm : 1 ≤ m) (hn : 3 ≤ N) (hN : 1 ≤ decayPower S * ((N+1:ℕ):ℝ))
    (hρ : 0 < ρ) (hZ : 1 ≤ Z) (hslow : slow m (N+1) ρ)
    (hC : 1 ≤ C) (he : 0 ≤ ε) (he' : ε ≤ 1/2)
    (cut : ∀ Y, RegularAxis Y → Cutting Y) (v : ℝ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ j X,
      (∀ I, Windows S v F ε C m I (allowance ρ Z I j) X) →
        Action S F v ε (speedCap F) L N j X := by
  let D := max (2*F.C+1) v
  obtain ⟨C₁,_,hex⟩ := exhibits (v:=v) s f hm hN hρ hZ hslow hC he
  obtain ⟨K,_,hK⟩ := s.vanish
  obtain ⟨L,hL⟩ := eventually_atTop.1 ((eventually_ge_atTop (1:ℝ)).and
    ((s.grow.eventually (eventually_ge_atTop (1:ℝ))).and (f.linear.and
      ((eventually_ge_atTop C₁).and ((eventually_ge_atTop (room F)).and
        ((eventually_ge_atTop (2*D*totalCharge (decayPower S))).and ((eventually_ge_atTop K).and
          ((eventually_ge_atTop (2*F.slope+2)).and (eventually_ge_atTop (1/speedCap F))))))))))
  refine ⟨L,(hL L le_rfl).1,?_⟩
  intro j X hw
  have hr := (hw (true,0)).1
  have h : ∀ T A, L ≤ T → L ≤ A → Scope S j N T A → ∀ o,
      Below F T (decayPower S) (A^N*T) (A^N*S.W T) v ε (A^3*S.B T) X o ∧
      (2*(A^3*S.B T) ≤ speedCap F*T →
        Above F T (A^N*T) (A^N*S.W T) (A^N*S.B T) v ε (speedCap F) (A^3*S.B T) X o) := by
    intro T A hT hA c o
    obtain ⟨_,hb,hl,_⟩ := hL T hT
    obtain ⟨ha,_,_,h₁,hroom,hD,hk,hfa,hq⟩ := hL A hA
    obtain ⟨h0,h1,h2⟩ := zero_charge s c.ht (cap_pos f) (hK T c.ht) ha hk hfa hq
    refine assemble s f he he' cut hr (le_max_left _ _) (le_max_right _ _) c.ht hb hl
      hroom hD hn h0 h1 h2 ?_ o
    have ht := (c.nonneg s).1
    have he₁ : C₁*S.B T*A ≤ A^2*S.B T := by
      linarith only [mul_le_mul_of_nonneg_right h₁
        (mul_nonneg (s.pos T ht).le (zero_le_one.trans ha))]
    intro I hI
    exact hex j T A (c.raise (Nat.le_succ N)) _ he₁ h0 I X
      (hI.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (Nat.le_succ N)) ht.le)) (hw I)
  exact ⟨cut _ hr,(fun T A ht ha c o => (h T A ht ha c o).1),
    fun T A ht ha c hq o => (h T A ht ha c o).2 hq⟩

end AllScales

end TetrominoDeposition.Shells.Variables.BarSwap
