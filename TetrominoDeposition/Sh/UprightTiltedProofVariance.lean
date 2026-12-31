/-
Le Chen. T:sh-order, I10d. P:sh-bar-count III.2. Book, Chapter 20. The variance bound
with a common exponent and prefactor for every m. Adapted from Shells.Tilted.Variance.
-/
module

public import TetrominoDeposition.Sh.UprightTiltedProofRenewals
public import TetrominoDeposition.Shells.Tilted.Variance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.TiltedPanel

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)
open Shells.Tilted

open Cell (RecordZ)
open Cell.Chord
open Graphical (Counts Time good)
open Variables (Scales)
open Diameter PassageAgreement HistoryJoin TetrominoDeposition.Shells.Dual

universe u

variable {S : Scales} {v : ℝ → ℝ}

/-- The variance on films. The moment H is supplied separately. -/
theorem film_variance (paths : UprightPaths.{u})
    (hv : Upright.Speed.{u} v) (hS : S.Physical v)
    (hF : Upright.FixedTails.{u} (v 0) S.B) (hd : Upright.TwoBins.{u} (v 0) S)
    {P₀ : ℝ} (hP : 0 ≤ P₀) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ m : ℕ, 1 ≤ m → ∃ r₁ : ℝ, S.t₀ ≤ r₁ ∧
      ∀ (ρ : Measure Film) [IsProbabilityMeasure ρ], MarkedClocks 1 ρ frames flags →
        ∀ (r : Time) (p H : ℝ), r₁ ≤ (r:ℝ) → |p| ≤ P₀ →
          let Z := barExcess frames flags v (p/S.B r) (m*r)
          AEMeasurable Z ρ → MemLp Z 2 ρ → Integrable (fun f => Z f^4) ρ →
          ∫ f, Z f^4 ∂ρ ≤ H*(m*S.B r)^4 →
          variance Z ρ ≤ (K+16*H)*(m:ℝ)^(2-δ)*S.B r^2 := by
  have hst : Standing S v := ⟨hS,hv.1,hv.2.1⟩
  obtain ⟨q₁,c₀,C,c,ν,T,hq₁,hc₀,hC,hc,hν,hν₁,hT,hblk⟩ := blocks_tail.{u} paths hv hS hF hd
  obtain ⟨q₀,θ,A,hq₀,hθ,hA,hsq⟩ := renewal_squares paths hst hc₀ hC hq₁
  obtain ⟨D,d,r₂,hD,hd₀,hr₂,hpath⟩ := path_tail.{u} paths hS hF hP
  obtain ⟨ε,δ,hε,hε₁,hδ,hδ₁,hpow⟩ := power_choice hθ hS.b_lt.le
  obtain ⟨J,hJ,hdec⟩ := power_decay (lt_min hd₀ hc) (mul_pos hε hν) 11
  let G := max D (C*S.R)
  have hD₀ : 0 < D := by linarith
  have hG : 0 < G := lt_max_of_lt_left hD₀
  have hCG : C ≤ G := (le_mul_of_one_le_right hC.le hS.R_ge).trans (le_max_right _ _)
  let K₁ := D+4*C*D
  have hK₁ : 0 < K₁ := by positivity
  refine ⟨5*A*G^2+K₁*J,δ,by positivity,hδ,hδ₁,fun m hm => ?_⟩
  have hx : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hx₀ : (0:ℝ) < m := by linarith
  let Y := (m:ℝ)^ε
  have hY : 1 ≤ Y := Real.one_le_rpow hx hε.le
  have hY₀ : 0 < Y := by linarith
  have hYm : Y ≤ m := by simpa using Real.rpow_le_rpow_of_exponent_le hx hε₁
  have hL : 1 ≤ D*m*Y := by
    have h₁ : 1 ≤ D*m := one_le_mul_of_one_le_of_one_le hD hx
    exact one_le_mul_of_one_le_of_one_le h₁ hY
  have hL₀ : 0 < D*m*Y := by linarith
  obtain ⟨r₄,hr₄⟩ := eventually_atTop.mp
    (hst.u_tendsto.eventually (gt_mem_nhds (show 0 < q₀/(D*m*Y) by positivity)))
  refine ⟨max r₂ (max (T*Y) r₄),hr₂.trans (le_max_left _ _),?_⟩
  intro ρ _ hmρ r p H hr hp Z hZ hZ₂ hZ₄ hH
  have hrr₂ : r₂ ≤ (r:ℝ) := (le_max_left _ _).trans hr
  have hrT : T*Y ≤ (r:ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hr
  have hrr₄ : r₄ ≤ (r:ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hr
  have hrt : S.t₀ ≤ (r:ℝ) := hr₂.trans hrr₂
  have hr₀ : (0:ℝ) < r := hS.t₀_pos.trans_le hrt
  have hB := hS.pos r hr₀
  have hLr : D*m*Y*S.W r ≤ q₀*r := by
    have h₁ := (hr₄ r hrr₄).le
    rw [le_div_iff₀ hL₀] at h₁
    rw [Standing.W_eq_mul hr₀]
    nlinarith
  -- the sample space for the estimates
  let Q : Measure (ULift.{u} Film) := ρ.map ULift.up
  have hup : MeasurePreserving (ULift.up.{u} : Film → _) ρ Q := ⟨measurable_up,rfl⟩
  have hQ : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff measurable_up.aemeasurable).mpr inferInstance
  have hdown : MeasurePreserving (ULift.down.{u} : _ → Film) Q ρ := by
    refine ⟨measurable_down,?_⟩
    rw [Measure.map_map measurable_down measurable_up]
    exact Measure.map_id
  have hmu := Ring.Join.pull_marked hmρ hdown
  let μ := (ρ.prod ρ).prod ρ
  let R : ℕ → Film × Film → Film := fun i p => renew (i*r) r p.1 p.2
  have hR : ∀ i, MeasurePreserving (R i) (ρ.prod ρ) ρ := fun i => renew_mp hmρ _ _
  let X : (Film × Film → Film) → (Film × Film) × Film → AxisZ := fun s w =>
    filmAxis (Cell.stored frames flags w.2) (s w.1)
  have hfst : MeasurePreserving Prod.fst (ρ.prod ρ) ρ := measurePreserving_fst
  let L := D*m*Y*S.W r
  let W := D*m*Y*S.B r
  let B₁ : (Film × Film → Film) → Set ((Film × Film) × Film) := fun s =>
    {w | ¬ AllBlocks S v c₀ C q₁ L Y (X s w) (-(m*r)) r m}
  let B₂ : Set ((Film × Film) × Film) := {w | ¬ PathGood S v P₀ L W (X Prod.fst w) r m}
  have hB₁ : ∀ s, MeasurePreserving s (ρ.prod ρ) ρ →
      μ.real (B₁ s) ≤ 2*C*(m:ℝ)^2*(D*m*Y)*Real.exp (-(c*Y^ν)) := fun s hs =>
    (pull_bad (sight_mp.{u} hs) (Eventually.of_forall fun w hw => hw)).trans
      (hblk _ Q _ _ hmu m (-(m*r)) r (D*m*Y) Y hm hL hY hrT)
  have hB₂ : μ.real B₂ ≤ D*Real.exp (-(d*Y)) :=
    (pull_bad (sight_mp.{u} hfst) (Eventually.of_forall fun w hw => hw)).trans
      (hpath _ Q _ _ hmu m r Y hm hrr₂ hY)
  let Bad := (B₂ ∪ B₁ Prod.fst) ∪ ⋃ i ∈ Finset.range m, B₁ (R i)
  set E := Real.exp (-(min d c*(m:ℝ)^(ε*ν)))
  have hE : 0 < E := Real.exp_pos _
  have hYν : Y^ν = (m:ℝ)^(ε*ν) := (Real.rpow_mul hx₀.le _ _).symm
  have hmν : (0:ℝ) < (m:ℝ)^(ε*ν) := Real.rpow_pos_of_pos hx₀ _
  have e₁ : Real.exp (-(c*Y^ν)) ≤ E := by
    rw [hYν]
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hmν.le))
  have e₂ : Real.exp (-(d*Y)) ≤ E := by
    have h₁ : (m:ℝ)^(ε*ν) ≤ Y := Real.rpow_le_rpow_of_exponent_le hx
      (mul_le_of_le_one_right hε.le hν₁)
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul (min_le_left _ _) h₁ hmν.le hd₀.le))
  have hBad : μ.real Bad ≤ K₁*(m:ℝ)^5*E := by
    let b := 2*C*(m:ℝ)^2*(D*m*Y)*E
    have hb₀ : 0 ≤ b := by positivity
    have hb : ∀ s, MeasurePreserving s (ρ.prod ρ) ρ → μ.real (B₁ s) ≤ b := fun s hs =>
      (hB₁ s hs).trans (mul_le_mul_of_nonneg_left e₁ (by positivity))
    have h₁ : μ.real (⋃ i ∈ Finset.range m, B₁ (R i)) ≤ m*b := by
      refine (measureReal_biUnion_finset_le _ _).trans
        ((Finset.sum_le_card_nsmul _ _ _ fun i _ => hb _ (hR i)).trans (le_of_eq ?_))
      rw [Finset.card_range,nsmul_eq_mul]
    have h₂ : μ.real Bad ≤ (D*E+b)+m*b := (measureReal_union_le _ _).trans
      (add_le_add ((measureReal_union_le _ _).trans (add_le_add
        (hB₂.trans (mul_le_mul_of_nonneg_left e₂ hD₀.le)) (hb _ hfst))) h₁)
    have h₃ : b ≤ 2*C*D*(m:ℝ)^4*E := by
      calc b ≤ 2*C*(m:ℝ)^2*(D*m*m)*E := by simp only [b]; gcongr
        _ = _ := by ring
    have h₄ : (1:ℝ) ≤ (m:ℝ)^5 := one_le_pow₀ hx
    calc _ ≤ D*E+(1+m)*b := h₂.trans_eq (by ring)
      _ ≤ D*E+(m+m)*(2*C*D*(m:ℝ)^4*E) := by gcongr
      _ = D*E*1+4*C*D*(m:ℝ)^5*E := by ring
      _ ≤ D*E*(m:ℝ)^5+4*C*D*(m:ℝ)^5*E := by gcongr
      _ = _ := by simp only [K₁]; ring
  -- the bound on the good event
  let F : Film × Film → ℝ := fun p => ∑ i ∈ Finset.range m, max 0 (Z p.1-Z (R i p))^2
  let V := 5*A*G^2*(m:ℝ)^(2-δ)*S.B r^2
  have hready : ∀ s, MeasurePreserving s (ρ.prod ρ) ρ → ∀ᵐ w ∂μ, Ready (s w.1) :=
    fun s hs => (hs.comp measurePreserving_fst).quasiMeasurePreserving.ae (ready hmρ)
  have hcut : ∀ s, MeasurePreserving s (ρ.prod ρ) ρ → ∀ᵐ w ∂μ, Cutting (X s w) := fun s hs => by
    have h₁ := (sight_mp.{u} hs).quasiMeasurePreserving.ae
      (lineInput.{u}.2.2 1 zero_lt_one _ Q _ _ hmu)
    filter_upwards [h₁] with w hw
    exact (lineInput.{u}.2.1 _ hw.1).1
  have hgood : ∀ᵐ w ∂μ, w ∉ Bad → F w.1 ≤ V := by
    filter_upwards [hready _ hfst,hcut _ hfst,ae_all_iff.mpr fun i => hready _ (hR i),
      ae_all_iff.mpr fun i => hcut _ (hR i)] with w h₁ h₂ h₃ h₄ hw
    obtain ⟨hw₁,hw₂⟩ := not_or.mp hw
    obtain ⟨hw₃,hw₄⟩ := not_or.mp hw₁
    have hw₅ : ∀ i < m, AllBlocks S v c₀ C q₁ L Y (X (R i) w) (-(m*r)) r m := fun i hi =>
      not_not.mp fun h => hw₂ (mem_biUnion (Finset.mem_range.mpr hi) h)
    have h₅ := hsq m r w.1.1 w.1.2 (Cell.stored frames flags w.2) (p/S.B r) Y L W hm hr₀ hY₀.le
      (by positivity) hLr h₁ (fun i _ => h₃ i) h₂ (fun i _ => h₄ i)
      (not_not.mp hw₃ p hp) (not_not.mp hw₄) hw₅
    refine h₅.trans ?_
    have hBm : S.B (m*r) ≤ S.R*(m:ℝ)^S.b*S.B r := by
      have h₆ := hS.upperRatio hrt (le_mul_of_one_le_left hr₀.le hx)
      rwa [mul_div_cancel_right₀ _ hr₀.ne'] at h₆
    have hE₁ : C*S.B (m*r)*Y ≤ G*(m:ℝ)^S.b*Y*S.B r := by
      calc _ ≤ C*(S.R*(m:ℝ)^S.b*S.B r)*Y := by gcongr
        _ = C*S.R*((m:ℝ)^S.b*Y*S.B r) := by ring
        _ ≤ G*((m:ℝ)^S.b*Y*S.B r) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ = _ := by ring
    have hE₂ : C*S.B r*Y ≤ G*Y*S.B r := by
      calc _ = C*(Y*S.B r) := by ring
        _ ≤ G*(Y*S.B r) := mul_le_mul_of_nonneg_right hCG (by positivity)
        _ = _ := by ring
    have hE₃ : W ≤ G*m*Y*S.B r := by
      calc _ = D*(m*Y*S.B r) := by simp only [W]; ring
        _ ≤ G*(m*Y*S.B r) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ = _ := by ring
    have hBmr : 0 < S.B (m*r) := hS.pos _ (by positivity)
    have hW₀ : 0 ≤ W := by positivity
    calc _ ≤ A*(((m:ℝ)^(-θ)*(G*m*Y*S.B r)+G*(m:ℝ)^S.b*Y*S.B r)*(G*m*Y*S.B r+m*(G*Y*S.B r))+
          m*(G*Y*S.B r)^2) := by gcongr
      _ = A*(((m:ℝ)^(-θ)*(G*m*Y)+G*(m:ℝ)^S.b*Y)*(G*m*Y+m*(G*Y))+m*(G*Y)^2)*S.B r^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hpow A G hA.le hG.le m hx) (sq_nonneg _)
  obtain ⟨hi₁,hi₂,hi₃,hi₄⟩ := decrease_moment hmρ hZ hZ₄ m r
  have hμ : MeasurePreserving Prod.fst μ (ρ.prod ρ) := measurePreserving_fst
  let l := (m:ℝ)^6*S.B r^2
  have hl : 0 < l := by positivity
  have hsplit := split_integral (μ := μ) (F := fun w => F w.1) (Bad := Bad) (V := V)
    (by positivity) hl (hμ.integrable_comp_of_integrable hi₂)
    (hμ.integrable_comp_of_integrable hi₃) hgood
  have hI : ∀ g : Film × Film → ℝ, ∫ w, g w.1 ∂μ = ∫ p, g p ∂(ρ.prod ρ) := fun g => by
    rw [integral_fun_fst (μ := ρ.prod ρ) (ν := ρ) g,probReal_univ,one_smul]
  rw [hI F,hI fun p => F p^2] at hsplit
  have hvar : variance Z ρ ≤ ∫ p, F p ∂(ρ.prod ρ) := by
    refine (variance_exchange hmρ hZ₂ m r ?_).trans (le_of_eq ?_)
    · filter_upwards [(blend_mp hmρ (m*r)).quasiMeasurePreserving.ae (ready hmρ),
        (measurePreserving_snd (μ := ρ) (ν := ρ)).quasiMeasurePreserving.ae (ready hmρ)]
        with p h₁ h₂
      exact early_score paths h₁ h₂ (early_attach _ _ _) _
    · exact (integral_finsetSum _ fun i hi => hi₁ i (Finset.mem_range.mp hi)).symm
  have hx₁ : (1:ℝ) ≤ (m:ℝ)^(2-δ) := Real.one_le_rpow hx (by linarith)
  have hH₀ : 0 ≤ H := by
    have h₁ : 0 ≤ ∫ f, Z f^4 ∂ρ := integral_nonneg fun f => by positivity
    exact nonneg_of_mul_nonneg_left (h₁.trans hH) (by positivity)
  have hb₁ : l*μ.real Bad ≤ K₁*J*S.B r^2 := by
    calc _ ≤ l*(K₁*(m:ℝ)^5*E) := mul_le_mul_of_nonneg_left hBad hl.le
      _ = K₁*((m:ℝ)^11*E)*S.B r^2 := by simp only [l]; ring
      _ ≤ _ := by have := hdec m hx; gcongr
  have hb₂ : (∫ p, F p^2 ∂(ρ.prod ρ))/l ≤ 16*H*S.B r^2 := by
    rw [div_le_iff₀ hl]
    calc _ ≤ 16*(m:ℝ)^2*(H*(m*S.B r)^4) := hi₄.trans (by gcongr)
      _ = _ := by simp only [l]; ring
  calc _ ≤ V+K₁*J*S.B r^2+16*H*S.B r^2 := hvar.trans (hsplit.trans (by gcongr))
    _ = 5*A*G^2*(m:ℝ)^(2-δ)*S.B r^2+(K₁*J+16*H)*S.B r^2*1 := by simp only [V]; ring
    _ ≤ 5*A*G^2*(m:ℝ)^(2-δ)*S.B r^2+(K₁*J+16*H)*S.B r^2*(m:ℝ)^(2-δ) := by gcongr
    _ = _ := by ring

/-- E:tt-variance on every sample. -/
theorem variance_bound (paths : UprightPaths.{u})
    (hv : Upright.Speed.{u} v) (hS : S.Physical v)
    (hF : Upright.FixedTails.{u} (v 0) S.B) (hd : Upright.TwoBins.{u} (v 0) S) :
    Upright.VarianceBound.{u} S v := by
  intro P₀
  obtain ⟨K,δ,hK,hδ,-,hvar⟩ := film_variance.{u} paths hv hS hF hd (abs_nonneg P₀)
  obtain ⟨H,r₂,hH,hr₂,hfour⟩ := excess_fourth.{u} paths hS hF (abs_nonneg P₀)
  refine ⟨K+16*H,δ,by positivity,hδ,fun m hm => ?_⟩
  obtain ⟨r₁,-,h⟩ := hvar m hm
  refine ⟨max r₁ r₂,hr₂.trans (le_max_right _ _),fun Ω _ P _ N hn r p hr hp => ?_⟩
  let M : Ω → Cell.Bits := fun _ => full
  have hmk : MarkedClocks 1 P N M := Mix.plain_clocks hn
  intro F
  have hp' := hp.trans (le_abs_self P₀)
  have ht : (((m:Time)*r:Time):ℝ) = m*r := by push_cast; rfl
  obtain ⟨h₁,h₂,h₃⟩ := hfour Ω P N M hmk m r p (m*r) ((le_max_right _ _).trans hr)
    (by exact_mod_cast hm) hp' ht
  have hF₂ : MemLp F 2 P := (memLp_two_iff_integrable_sq h₁.aestronglyMeasurable).mpr
    (((integrable_const 1).add h₂).mono' (h₁.aestronglyMeasurable.pow 2)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        change F ω^2 ≤ 1+F ω^4
        nlinarith [sq_nonneg (F ω^2-1),sq_nonneg (F ω)]))
  refine ⟨hF₂,?_⟩
  obtain ⟨ρ,hρ,hmρ,-⟩ := build_model hmk
  let Z := barExcess frames flags v (p/S.B r) (m*r)
  have hid : IdentDistrib F Z P ρ :=
    (field_law hmk.1 hmρ.1 (m*r) (p/S.B r) 0).comp (measurable_id.sub_const _)
  have hid₄ : IdentDistrib (fun ω => F ω^4) (fun f => Z f^4) P ρ :=
    hid.comp (measurable_id.pow_const 4)
  rw [hid.variance_eq]
  exact h ρ hmρ r p H ((le_max_left _ _).trans hr) hp' hid.aemeasurable_snd
    (hid.memLp_iff.mp hF₂) (hid₄.integrable_iff.mp h₂) (hid₄.integral_eq ▸ h₃)

end TetrominoDeposition.Sh.Upright.TiltedPanel
