/-
Le Chen. Subpath estimates on one representative, including equal layers. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Charge

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {X Y : AxisZ} {S : Scales} {F : Shape} {V : ℝ → ℝ}
  {T A R v B₀ ε γ Z C u M h ρ E : ℝ} {j m N : ℕ} {I : Band} {o : ZeroOption}
  {a b : Layer} {p : History} {x y : ℤ}

/-- One endpoint in the window suffices. The other endpoint, which
may be the farthest site on a proposed connection, can lie outside. -/
def Single (F : Shape) (I : Band) (v ε T γ E M : ℝ) (Y : AxisZ) :=
  ∀ a b, IsLayer none a → IsLayer none b → a ≤ b →
    left I ≤ time a → time b ≤ right I → time b - time a ≤ T →
    ∀ x y : ℤ, min |(x:ℝ)| |(y:ℝ)| ≤ M →
      let h := time b - time a
      let z := (y:ℝ)-x
      (∀ p, Endpoints Y none a b x y p →
        (1-ε)*F.Φ h z - E*toll T γ h ^ 2 ≤ p.cost v) ∧
      (0 < h → |z| ≤ F.q*h → E*toll T γ h ≤ h →
        ∃ p, Endpoints Y none a b x y p ∧ p.cost v ≤ (1+ε)*F.Φ h z + E*toll T γ h)

lemma paid_single (s : S.Physical V) (f : F.Valid S V B₀) (ht : 1 ≤ T)
    (he : 0 ≤ ε) (hE : 0 ≤ E) (h0 : 2*F.slope+2 ≤ E*toll T (decayPower S) 0 ^ 2)
    (pay : Paid S m C u T E M I) (slab : Slab S v F ε C m I u Y) :
    Single F I v ε T (decayPower S) E M Y := by
  intro a b ha hb hab hl hr hh x y hx
  dsimp only
  have hd := time_mono hab
  have hs : time b - time a ≤ span I := by linarith [face_order I]
  obtain ⟨h1,h2⟩ := pay _ _ hh hs (le_min (abs_nonneg _) (abs_nonneg _)) hx
  rcases hd.eq_or_lt with heq|hlt
  · refine ⟨?_,fun hpos => False.elim (by linarith)⟩
    rintro p ⟨⟨hp,rfl,rfl⟩,rfl,rfl⟩
    have hp' := point_lower f hp heq he h0 v
    unfold History.duration at hp'
    rw [heq,sub_self] at hp' ⊢
    exact hp'
  have hu := toll_one ht s.decay_pos hh
  have hp : 0 < T := by linarith
  have hi : E*toll T (decayPower S) (time b-time a) ^ 2 ≤
      E*toll T (decayPower S) (time b-time a) :=
    by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by unfold toll; positivity) hu) hE
  obtain ⟨hlo,hup⟩ := slab a b ha hb hl hr hlt x y
  refine ⟨fun p h => (sub_le_sub_left h2 _).trans (hlo p h),?_⟩
  intro _ hcone hlen
  obtain ⟨p,hp,hw⟩ := hup hcone (h1.trans (hi.trans hlen))
  exact ⟨p,hp,hw.trans (add_le_add le_rfl (h2.trans hi))⟩

lemma Paid.more {E' : ℝ} (h : Paid S m C u T E M I) (hle : E ≤ E') :
    Paid S m C u T E' M I := by
  intro t x ht hi hx hx'
  obtain ⟨ha,hb⟩ := h t x ht hi hx hx'
  have hs := mul_le_mul_of_nonneg_right hle (sq_nonneg (toll T (decayPower S) t))
  exact ⟨ha.trans hs,hb.trans hs⟩

end TetrominoDeposition.Shells.Variables
