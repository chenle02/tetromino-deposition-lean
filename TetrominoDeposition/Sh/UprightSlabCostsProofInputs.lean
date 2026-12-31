/-
Le Chen. T:sh-order, I10e. P:sh-bar-count III.3. Book, Chapter 20. Transfer the three
given comparison estimates to arbitrary deterministic windows.
-/
module

public import TetrominoDeposition.Sh.UprightSlabCostsProofWorld

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Slab

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)

open PanelShift (slide carry)
open HistoryJoin (slide_layer)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {f : Ω → AxisZ} {S : Scales} {v : ℝ → ℝ}

/-- The tilt estimate centered at z and at a real origin. -/
def Tilt (P : Measure Ω) (f : Ω → AxisZ) (S : Scales) (v : ℝ → ℝ) : Prop :=
  ∀ D P₀ ξ : ℝ, 0 < D → 0 < P₀ → 0 < ξ → ∃ C c M₀ r₀ : ℝ, 0 < C ∧ 0 < c ∧
    ∀ K r e z p : ℝ, M₀ ≤ K → r₀ ≤ r → |p| ≤ P₀ →
      P.real {w | ¬ ∀ (a b : Layer) (q : History),
        IsLayer none a → IsLayer none b → time a = e → time b = e + K*r →
        q.Across (f w) none a b → |(q.start:ℝ) - z| ≤ D * K * S.B r ^ 2 →
        p * q.displacement / S.B r - cost (v 0) q ≤
          K * r * kappa v (p/S.B r) + ξ * K * S.B r} ≤ C * Real.exp (-(c*K))

lemma World.tilt (hw : World P f) (paths : UprightPaths.{u}) (h : Dual.Standing S v)
    (hT : UniformTilt.{u} S v) : Tilt P f S v := by
  intro D P₀ ξ hD hP hξ
  obtain ⟨C,c,M₀,r₀,hC,hc,hM,hr₀,hT⟩ := hT (2*D) P₀ ξ (by positivity) hP hξ
  refine ⟨C,c,M₀,r₀,hC,hc,?_⟩
  intro K r e z p hK hr hp
  have hKr := mul_pos (zero_lt_one.trans_le (hM.trans hK))
    (h.t₀_pos.trans_le (hr₀.trans hr))
  refine hw.use_slab paths (hT 1 K r (z-D*K*S.B r^2) p hK hr hp) (e+K*r+1) ?_
  intro n X _ hx ok a b q ha hb ha' hb' hq hz
  have hq' := hx.pull (by linarith : time b < e+K*r+1) hq
  have hz' : ((carry (-(e+K*r+1)) q).start : ℝ) ∈
      Icc (z-D*K*S.B r^2) (z-D*K*S.B r^2 + 2*D*K*S.W r) := by
    change (q.start : ℝ) ∈ Icc _ (_ + 2*D*K*S.B r^2)
    constructor <;> linarith [(abs_le.mp hz).1,(abs_le.mp hz).2]
  have key := ok _ _ (shifted_panel ha hb ha' hb' hKr) _ hq' hz'
  rw [carry_finish, carry_cost] at key
  rw [History.displacement, Int.cast_sub]
  exact key

/-- Only a single short comparison per window is needed. -/
def Short (P : Measure Ω) (f : Ω → AxisZ) (B : ℝ → ℝ) (w : ℝ) : Prop :=
  ∀ D : ℝ, 1 ≤ D → ∃ C k : ℝ, 0 < C ∧ 0 < k ∧
    ∀ e z u t : ℝ, 1 ≤ u → C * u^k ≤ t →
      P.real {ω | ¬ ∀ (a b : Layer) (x y : ℤ), IsLayer none a → IsLayer none b →
        e ≤ time a → time b ≤ e + D * t → t/2 ≤ time b - time a → time b - time a ≤ 2 * t →
        |(x:ℝ) - z| ≤ D * B t ^ 2 → |(y:ℝ) - z| ≤ D * B t ^ 2 →
        Reach (f ω) w a b x y (C * B t * u^k)} ≤ C * Real.exp (-u)

lemma World.short (hw : World P f) (paths : UprightPaths.{u}) (h : Dual.Standing S v)
    (hj : OneScale.{u} (v 0) S) : Short P f S.B (v 0) := by
  intro D hD
  obtain ⟨C,k,hC,hk,hj⟩ := hj D hD
  have ht₀ := h.t₀_pos
  refine ⟨C+S.t₀,k,by positivity,hk,?_⟩
  intro e z u t hu ht
  have huk : 1 ≤ u^k := Real.one_le_rpow hu hk.le
  have ht' : S.t₀ ≤ t := by nlinarith
  have ht0 : 0 < t := ht₀.trans_le ht'
  have hBt := h.B_pos ht0
  have hc := hj 1 z u t hu ht' (by nlinarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show C ≤ C+S.t₀ by linarith)
    (Real.exp_pos (-u)).le)
  refine hw.use_slab paths hc (e+D*t+1) ?_
  intro n X _ hx ok a b i j ha hb ha' hb' hl hr hi hj'
  have hi' : inside 1 (D*t) (slide (-(e+D*t+1)) a) (slide (-(e+D*t+1)) b) := by
    refine ⟨shifted_span _ ha hb (earlier (by linarith : time a < time b)).le
      (by linarith),?_,?_⟩
    · change _ ≤ time a + _
      rw [NNReal.coe_one]
      linarith
    · change time b + _ ≤ _
      rw [NNReal.coe_one]
      linarith
  have he : time (slide (-(e+D*t+1)) b) - time (slide (-(e+D*t+1)) a) =
      time b - time a := by simp [PanelShift.slide,time]
  obtain ⟨p,hp,hs,hf,hcost⟩ := hx.push (a := a) (b := b) (by linarith)
    (ok _ _ i j hi' (hl.trans he.ge) (he.le.trans hr) hi hj')
  refine ⟨p,hp,hs,hf,hcost.trans ?_⟩
  gcongr
  linarith

/-- Retrieve the finite optimizer certified by a pair of prescribed bins. -/
lemma World.upper_bins (hw : World P f) (paths : UprightPaths.{u}) (h : Dual.Standing S v)
    (hbins : PrescribedBins.{u} S v) {D ξ : ℝ} (hD : 0 < D) (hξ : 0 < ξ) :
    ∃ C c ν K₀ r₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ν ∧ 1 ≤ K₀ ∧ S.t₀ ≤ r₀ ∧
      ∀ K r e z₁ z₂ : ℝ, K₀ ≤ K → r₀ ≤ r → |z₁-z₂| ≤ D*K*S.B r^2 →
        P.real {w | ¬ ∀ (a b : Layer) (x y : ℤ),
          IsLayer none a → IsLayer none b → time a = e → time b = e+K*r →
          |(x:ℝ)-z₁| ≤ S.B r^2 → |(y:ℝ)-z₂| ≤ S.B r^2 →
          Reach (f w) (v 0) a b x y
            (K*r*Dual.phi v (((y:ℝ)-x)/(K*r))+ξ*K*S.B r)} ≤ C*Real.exp (-(c*K^ν)) := by
  obtain ⟨C,c,ν,K₀,r₀,hC,hc,hν,hK₀,hr₀,hb⟩ := hbins D ξ hD hξ
  refine ⟨C,c,ν,K₀,r₀,hC,hc,hν,hK₀,hr₀,?_⟩
  intro K r e z₁ z₂ hK hr hz
  have hKr := mul_pos (zero_lt_one.trans_le (hK₀.trans hK))
    (h.t₀_pos.trans_le (hr₀.trans hr))
  refine hw.use_slab paths (hb 1 K r z₁ z₂ hK hr hz) (e+K*r+1) ?_
  intro n X hn hx ok a b x y ha hb' ha' hb'' h₁ h₂
  have hs := shifted_panel ha hb' ha' hb'' hKr
  obtain ⟨-, V, hV, hbound⟩ := ok _ _ hs x y h₁ h₂
  apply hx.push (by linarith)
  rcases (paths.maxima n hn _ _ hs.1).1 y x (v 0) with hno | ⟨p,hp,hi,hj,-,he,-⟩
  · rw [hno.1] at hV
    exact (WithTop.coe_ne_top hV.symm).elim
  · have hcost := WithTop.coe_injective (he.symm.trans hV)
    refine ⟨p,hp,hi,hj,?_⟩
    rw [hcost]
    linarith [(abs_le.mp hbound).2]

end TetrominoDeposition.Sh.Upright.Slab
