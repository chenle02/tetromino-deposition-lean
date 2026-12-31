/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. Choose a common
panel count and margins and apply the record bound. Adapted from Shells, Interior.TwinMargins,
Interior.TwinApply.
-/
module

public import TetrominoDeposition.Sh.UprightInteriorProofSupply
public import TetrominoDeposition.Sh.UprightInteriorProofOrigin
public import TetrominoDeposition.Sh.UprightInteriorProofTrials

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior.BarIn

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

section TwinMargins

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

structure TwinFit (K H h b x : ℝ) (m : ℕ) (t : ℝ) : Prop where
  panels : 0 < m
  pos : 0 < t
  slack : 0 < b
  width : D.W (m*t) ≤ m*D.W t
  height : K*D.B (m*t) ≤ K*m*D.B t
  losses : K*D.B (m*t) + H*D.B (m*t) ≤ m/8*(b*D.B t)
  start : x*D.W (m*t) ≤ D.W t
  near : x*D.W (m*t) ≤ h*D.W t

lemma twin_margins {K H h b : ℝ} (hK : 0 ≤ K) (hH : 0 < H) (hh : 0 < h) (hb : 0 < b) :
    ∀ᶠ m : ℕ in atTop, ∃ x₀ : ℝ, 0 < x₀ ∧
      ∀ x ∈ Ioc (0:ℝ) x₀, ∀ t, D.S.t₀ ≤ t → TwinFit D K H h b x m t := by
  have hs : ∀ᶠ m : ℕ in atTop, (8*(K+H)/b)^2 ≤ (m:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hs,eventually_gt_atTop (0:ℕ)] with m hm hm₀
  have hm' : (0:ℝ) < m := by positivity
  refine ⟨min 1 h / (m:ℝ),by positivity,?_⟩
  intro x hx t ht
  have ht₀ := zero_lt_one.trans_le (D.physical.t₀_ge.trans ht)
  have ht' := le_mul_of_one_le_left ht₀.le (Nat.one_le_cast.mpr hm₀)
  have hu := Diameter.power_width_linear D.physical ht ht'
  have hv := (D.physical.ratios t _ ht ht').2.2
  rw [mul_div_cancel_right₀ _ ht₀.ne'] at hu hv
  have hB := D.physical.pos t ht₀
  have hW := Diameter.power_width_pos D.physical ht₀
  have hs' := (div_le_iff₀ hB).mp hv
  have hw := mul_le_mul_of_nonneg_left hu hx.1.le
  rw [← mul_assoc] at hw
  have hx' := (le_div_iff₀ hm').mp hx.2
  refine ⟨hm₀,ht₀,hb,hu,?_,?_,?_,?_⟩
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (hs'.trans (mul_le_mul_of_nonneg_right ?_ hB.le)) hK
    exact Real.sqrt_le_self_iff.mpr (.inr (Nat.one_le_cast.mpr hm₀))
  · rw [← add_mul]
    have hh' : 8*(K+H) ≤ Real.sqrt m*b :=
      (div_le_iff₀ hb).mp ((Real.le_sqrt (by positivity) hm'.le).mpr hm)
    have hh'' := mul_le_mul_of_nonneg_right hh' (Real.sqrt_nonneg (m:ℝ))
    rw [mul_right_comm (Real.sqrt _) b,← sq,Real.sq_sqrt hm'.le] at hh''
    refine (mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ K+H)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hh'' hB.le]
  · exact hw.trans (mul_le_of_le_one_left hW.le (hx'.trans (min_le_left _ _)))
  · exact hw.trans (mul_le_mul_of_nonneg_right (hx'.trans (min_le_right _ _)) hW.le)

end TwinMargins

section TwinApply

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)
  {X Y : AxisZ} {p q : History} {a t K H L h b x : ℝ} {m : ℕ}

lemma twin_apply (hK : 0 ≤ K) (hL : 0 < L) (hfit : TwinFit D K H h b x m t)
    (hP : TwinReady X a t D.v (K*D.W (m*t)) (H*D.B (m*t)) m)
    (hQ : TwinReady Y a t D.v (K*D.W (m*t)) (H*D.B (m*t)) m)
    (he : ∀ z, ¬ Launch X (a+m*t) z) (hf : ∀ z, ¬ Launch Y (a+m*t) z)
    (hu : TwinControl X a t D.v (K*D.W (m*t)) (D.W t) (D.B t) L m)
    (hp : Spaced D.v a (a+m*t) (K*D.W (m*t)) (K*D.B (m*t)) (x*D.W (m*t)) X Y p q) :
    TwinHit D K (4*(K+L)) h b m a t (X,Y) := by
  obtain ⟨⟨ha,hc⟩,hs,⟨hd,hh⟩,hr,hw⟩ := hp
  have ht := hfit.pos
  have hm := hfit.panels
  have hT : 0 < (m:ℝ)*t := by positivity
  have hB := D.physical.pos _ ht
  have hW := Diameter.power_width_pos D.physical ht
  obtain ⟨hp',hs',_,_,hc'⟩ := twin_trim (v := D.v) hP.1 hT he ha
  obtain ⟨hq',hr',_,_,hh'⟩ := twin_trim (v := D.v) hQ.1 hT hf hd
  have hw' := twin_restrict_close hP.1 hQ.1 ha.1 hd.1 hw (.inl rfl) (.inl rfl)
    (twin_within hT ha) (twin_within hT hd)
  refine twin_record ht hm hW (by positivity : 0 < 4*(K+L))
    (mul_pos hfit.slack hB) hP hQ hp' hq' (hs'.symm ▸ hs) (hr'.symm ▸ hr)
    (hc'.trans_le hc) (hh'.trans_le hh) hfit.losses hw' hfit.start hfit.near ?_ ?_
  · exact twin_initial hK hW hfit.width hP.1 hp' (hs'.symm ▸ hs)
  · exact hu.bound hB hp' (hs'.symm ▸ hs) (hc'.trans_le (hc.trans hfit.height))

end TwinApply

end TetrominoDeposition.Shells.Interior.BarIn
