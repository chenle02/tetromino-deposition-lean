/-
Le Chen. Add the local connections, including the two optional decisions. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.LargeShift

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {X : AxisZ} {o : ZeroOption} {a b c : Layer} {M J v q s g D u w : ℝ}

variable {S : Scales} {F : Shape} {V : ℝ → ℝ} {B₀ ε G E T γ R : ℝ}

def LeafUpper (F : Shape) (T γ R M G v ε E : ℝ) (X : AxisZ) (o : ZeroOption) : Prop :=
  ∀ (I : Band) (a b : Layer), IsLayer o a → IsLayer o b → Passive a b →
    left I ≤ time a → time b ≤ right I → time a < time b →
    -R ≤ time a → time b ≤ R → time b - time a ≤ T →
    E*toll T γ (time b-time a) ≤ time b-time a →
    Offer F v ε M G (E*toll T γ (time b-time a)) X o a b

theorem sum_upper (f : F.Valid S V B₀) (ht : 0 < T) (hg : 0 < γ)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hE : 0 ≤ E) (h0 : 1 ≤ E * toll T γ 0)
    (hs : |s| ≤ q) (hq : 3*q ≤ F.q) (hq' : q ≤ 1) (hq0 : 1 ≤ q*(E*toll T γ 0))
    (hd : 2*F.C+1 ≤ D) (hv : v ≤ D) (hG : T*F.Φ 1 s + F.C*(J+1) ≤ G)
    (hr : RegularAxis X) (hc : Cutting X)
    (upper : LeafUpper F T γ R M G v ε E X o)
    (part : Partition T γ o a b w)
    (ha : -R ≤ time a) (hb : time b ≤ R) (hlen : time b - time a ≤ T) :
    Adjust X o M J v q s ((1+ε)*F.Φ 1 s) D a b (E*w) := by
  have h2 : 2 ≤ D := by linarith [f.C_ge]
  have hq0' := (abs_nonneg _).trans hs
  have hg' := f.nonneg 1 s zero_le_one
  induction part with
  | point la lb le ht' => exact adjust_point hr hc la lb le ht' h0 h2
  | @piece a b I la lb pass lt hleft hright =>
    have ht0 := sub_pos.mpr lt
    have hcst := mul_le_mul_of_nonneg_left (toll_mono ht hg ht0.le) hE
    rcases le_total (E*toll T γ (time b-time a)) (time b-time a) with h|h
    · exact adjust_large f he he' hd hs hq ht0 (h0.trans hcst)
        (hq0.trans (mul_le_mul_of_nonneg_left (hcst.trans h) hq0'))
        ((add_le_add (mul_le_mul_of_nonneg_right hlen hg') le_rfl).trans hG)
        (upper I a b la lb pass hleft hright lt ha hb hlen h)
    · exact adjust_short hr la lb (earlier lt).le pass hs hq' h
        (mul_nonneg (by linarith) hg') (by linarith) hv
  | cut l r il ir =>
    have hl := time_mono l.bounds.2.2
    have hr := time_mono r.bounds.2.2
    rw [mul_add]
    exact (il ha (hr.trans hb) (by linarith)).join hc l.bounds.2.2 r.bounds.2.2
      (ir (ha.trans hl) hb (by linarith))

end TetrominoDeposition.Shells.Variables
