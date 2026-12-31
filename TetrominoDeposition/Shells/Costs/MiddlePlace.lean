/-
Le Chen. The middle part at any place on the axis, and the change of the dual function
over nearby slopes. Book, Chapter 16 (L:tt-bins, upper bound).
-/
module

public import TetrominoDeposition.Shells.Costs.MiddlePart
public import TetrominoDeposition.Shells.Costs.LowerBins
public import TetrominoDeposition.Shells.Tilted.UniformJoin

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Costs

open Cell (AxisZ RecordZ)
open Cell.Chord
open Graphical (Counts Time)
open Variables (Scales kappa)
open Diameter PassageAgreement
open Tilted (gainAt)

universe u

/-- Two connections, one after the other. -/
lemma connected_join {X : AxisZ} {w K K' : ℝ} {a b c : Layer} {x y z : ℤ}
    (h : Connected X w a b x y K) (h' : Connected X w b c y z K') :
    Connected X w a c x z (K+K') := by
  obtain ⟨p,hp,hx,hy,hK⟩ := h
  obtain ⟨q,hq,hy',hz,hK'⟩ := h'
  obtain ⟨h₁,h₂⟩ := splice_two (CuttingPlanarity.cutting X) hp hq (hy.trans hy'.symm)
  refine ⟨p.join q,h₁,hx,h₂.trans hz,?_⟩
  refine le_trans (le_of_eq ?_) (add_le_add hK hK')
  simp only [History.cost,History.duration,splice_join_reward,h₁.2.1,h₁.2.2,hp.2.1,hp.2.2,
    hq.2.1,hq.2.2,Int.cast_add]
  ring

/-- The dual values are bounded at the slopes of one scale, and the dual function changes little
between nearby slopes (the bounded maximizing slopes). -/
lemma phi_close {S : Scales} {v : ℝ → ℝ} (h : Dual.Standing S v) {Q ξ : ℝ} (hQ : 0 ≤ Q)
    (hξ : 0 < ξ) :
    ∃ P₀ r₀ : ℝ, 1 ≤ P₀ ∧ S.t₀ ≤ r₀ ∧ ∀ r q : ℝ, r₀ ≤ r → |q| ≤ Q*S.u r →
      BddAbove (Dual.values v q) ∧ ∀ q' : ℝ, |q'| ≤ Q*S.u r →
        r*Dual.phi v q ≤ r*Dual.phi v q'+(ξ+P₀*(|q-q'|/S.u r))*S.B r := by
  obtain ⟨F,P₀,r₀,hP,hr₀,hF,hg⟩ := tilt_grid h hQ hξ
  have key : ∀ r q : ℝ, r₀ ≤ r → |q| ≤ Q*S.u r → ∀ s : ℝ, ∃ p ∈ F,
      r*(s*q-kappa v s) ≤ S.B r*(p*(q/S.u r)-gainAt S v r p+ξ) := by
    intro r q hr hq s
    have hr' : 0 < r := h.t₀_pos.trans_le (hr₀.trans hr)
    have hB := h.B_pos hr'
    have hu := h.u_pos hr'
    have hx : |q/S.u r| ≤ Q := by rwa [abs_div,abs_of_pos hu,div_le_iff₀ hu]
    obtain ⟨p,hp,hle⟩ := hg r (q/S.u r) hr hx (s*S.B r)
    refine ⟨p,hp,le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hle hB.le)⟩
    unfold gainAt
    rw [mul_div_cancel_right₀ _ hB.ne',Dual.u_eq]
    field_simp
  have hbdd : ∀ r q : ℝ, r₀ ≤ r → |q| ≤ Q*S.u r → BddAbove (Dual.values v q) := by
    intro r q hr hq
    have hr' : 0 < r := h.t₀_pos.trans_le (hr₀.trans hr)
    have hB := h.B_pos hr'
    have hu := h.u_pos hr'
    refine ⟨S.B r*(P₀*Q+ξ)/r,?_⟩
    rintro _ ⟨s,rfl⟩
    obtain ⟨p,hp,hle⟩ := key r q hr hq s
    rw [le_div_iff₀ hr',mul_comm]
    refine hle.trans (mul_le_mul_of_nonneg_left ?_ hB.le)
    have h₁ : p*(q/S.u r) ≤ P₀*Q := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul (hF p hp) ?_ (abs_nonneg _) (by linarith)
      rwa [abs_div,abs_of_pos hu,div_le_iff₀ hu]
    have h₂ : 0 ≤ gainAt S v r p := by
      unfold gainAt
      have := h.kappa_nonneg (p/S.B r)
      positivity
    linarith
  refine ⟨P₀,r₀,hP,hr₀,fun r q hr hq => ⟨hbdd r q hr hq,fun q' hq' => ?_⟩⟩
  have hr' : 0 < r := h.t₀_pos.trans_le (hr₀.trans hr)
  have hB := h.B_pos hr'
  have hu := h.u_pos hr'
  rw [← le_div_iff₀' hr']
  refine Dual.phi_le fun s => ?_
  rw [le_div_iff₀' hr']
  obtain ⟨p,hp,hle⟩ := key r q hr hq s
  refine hle.trans ?_
  have h₁ := mul_le_mul_of_nonneg_left
    (Dual.value_le_phi (hbdd r q' hr hq') (p/S.B r)) hr'.le
  have e : r*(p/S.B r*q'-kappa v (p/S.B r)) = S.B r*(p*(q'/S.u r)-gainAt S v r p) := by
    unfold gainAt
    rw [Dual.u_eq]
    field_simp
  rw [e] at h₁
  have h₂ : p*(q/S.u r)-p*(q'/S.u r) ≤ P₀*(|q-q'|/S.u r) := by
    rw [← mul_sub,← sub_div]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_div,abs_of_pos hu]
    exact mul_le_mul_of_nonneg_right (hF p hp) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_left h₂ hB.le
  linarith

/-- A stacked path at a place and a site on the axis of any clocks. -/
lemma place_stack (shift : AxisShift.{u}) {α : unitInterval} {ρ : Measure Film}
    [IsProbabilityMeasure ρ] (hm : MarkedClocks α ρ frames flags)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {M : Ω → Cell.Bits} (hc : MarkedClocks α P N M)
    (w : ℝ) (t : Time) (n : ℕ) (a : ℝ) (x : ℤ) (J : ℤ → ℝ → Prop) :
    (P.prod P).real {ω | ¬ ∃ (d : ℤ) (c : ℝ), J d c ∧
      Connected (Prod.map (Cell.stored N M) (Cell.stored N M) ω) w (before (a-n*t)) (before a)
        x (x+d) c} ≤ ρ.real {f | ¬ ∃ (d : ℤ) (c : ℝ), J d c ∧ Stacked w t n f 0 d c} := by
  obtain ⟨g,hg,hgood⟩ := Tilted.onto_axis shift hm hc a
  refine HistoryJoin.pull_bad ((roll_mp hm (-x)).comp hg) ?_
  filter_upwards [hgood] with ω hω hbad hcon
  obtain ⟨-,h,hL⟩ := hω
  obtain ⟨d,c,hJ,p,hp,hs,hd,hw⟩ := hcon
  refine hbad ⟨d,c,hJ,?_⟩
  have hp' := twin_roll x hp
  have e₀ : roll x ((roll (-x) ∘ g) ω) = g ω := by
    change roll x (roll (-x) (g ω)) = _
    rw [roll_sum]
    apply Subtype.ext
    apply Prod.ext <;> funext i <;> simp [roll,Graphical.shift,Graphical.shiftMarks]
  rw [e₀] at hp'
  have hT : (0:ℝ) ≤ n*t := by positivity
  have hX : ∀ s ∈ Ico (0:ℝ) (n*t), ∀ z, Launch (twin (g ω)) (-(n*t)+s) z ↔
      Launch (Prod.map (Cell.stored N M) (Cell.stored N M) ω) (a-n*t+s) z := by
    intro s hs z
    have h₀ : -(n*t)+s < 0 := by linarith [hs.2]
    have h₁ := hL _ h₀.ne z
    rw [show -(n*t)+s+a = a-n*t+s by ring] at h₁
    refine Iff.trans ?_ h₁
    have hn : ¬ 0 < -(n*t)+s := not_lt.mpr h₀.le
    unfold Launch
    rw [ite_eq_right hn,ite_eq_right hn]
    exact Iff.rfl
  obtain ⟨q,hq,a₁,a₂,-,a₃,a₄⟩ := panelShift _ _ _ _ _ hT hX _ hp'
  have a₁ : q.start = x := by
    rw [a₁]; change p.start - -x = x; rw [hs]; ring
  have hd' : p.finish = d := by
    rw [History.displacement,hs,sub_zero] at hd; exact hd
  refine ⟨q,?_,a₁,?_,?_⟩
  · have := hq
    unfold panel at this
    rwa [sub_add_cancel] at this
  · rw [a₂,Interior.shift_finish,hd']; ring
  · rw [← hw,History.cost,History.cost,a₃,a₄,Interior.shift_reward]
    exact le_rfl

end TetrominoDeposition.Shells.Costs
