/-
Le Chen. I5. Book, Chapter 20. Adapted from SQ1 Q7, Sh/Contacts/ BadStep, ScreenMenu,
Iterate.
-/
module

public import TetrominoDeposition.Sh.UprightContacts.LocalTests
public import TetrominoDeposition.Sh.UprightContacts.Core.WeightedDraw
public import TetrominoDeposition.Sh.UprightContacts.Core.AbsorbScale
public import TetrominoDeposition.Sh.UprightContacts.Core.Mark
public import TetrominoDeposition.Sh.UprightContacts.Core.ReadyEarn
public import TetrominoDeposition.Sh.UprightContacts.Core.GridTests
public import TetrominoDeposition.Sh.UprightContacts.Core.AbsorbPowers
public import TetrominoDeposition.Sh.UprightContacts.Core.Lengths
public import TetrominoDeposition.Sh.UprightContacts.ReplayDefs

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical
open Cell (ClockField fieldOf)
open Cell.Competition (countsOf)
open Cell.BoxRedraw (redraw)
open Cell.Redraw (TestList failed gate)
open BarTest (band)

/-- The menu and the tests can depend on the deterministic price and cut.
They need only exist when more than R units remain. The per-site failure
bound retains its prefix gate. The constant K precedes the data. -/
lemma menu_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hc : MarkedClocks 1 P N (fun _ => full))
    (hp : PathMaxima) (hs : ScoreMaxima) (t : Time)
    {A B : Sources} (hAB : Separated A B)
    {I : ℝ → ℝ} {ρ lam A₀ C₀ x b : ℝ} {w ℓ k m : ℕ}
    {R C p X E K om c₀ K₀ c J D c' : ℝ}
    (hl : Cell.Slab.Lengths I ρ lam A₀ C₀ x b w ℓ) (hx : 1 ≤ x) (hA : 1 ≤ A₀)
    (hxR : x < R) (hRp : R ≤ x^p) (hm : (m : ℝ) ≤ R) (hC : 0 ≤ C)
    (hxX : x ≤ X) (hX : X ≤ E * ℓ) (hJ : 0 ≤ J)
    (hK : Absorb.stepBudget k A₀ (2*C+3) p E C₀ ≤ K)
    (hred : ∀ s : Time, 0 < s → s ≤ t →
      ∀ (a i : ℤ) (lev : ℕ → ℕ) (u : ℕ → Time) (z : ℕ → ℤ) (F : ℕ → Set ClockField),
        TestList P N (fun _ => full) s i om c₀ K₀ c x lev u z (fun _ => univ) F →
        ∀ U : Set ClockField, MeasurableSet U →
          let H := gate N (fun _ => full) s U
          let T := {q | fieldOf (N q) full ∈ failed s (fun _ => univ) F}
          (∫⁻ q in H ∩ T, weight (N q) t A B a x k s ∂P) ≤
            ∑' j : ℕ, if x ≤ D * 2^j then
              ENNReal.ofReal (J * Real.exp (-c' * ((2 : ℝ)^j)^(1-om))) *
                (∫⁻ q in H, weight (N q) t A B a (D * 2^j) k s ∂P) else 0)
    (win : ∀ (a : ℤ) (s : Time), R < (s : ℝ) → s ≤ t →
      ∃ l v : Fin m → Time, (∀ j, l j ≤ v j) ∧ (∀ j, v j ≤ s) ∧
      ∃ (lev : ℤ → ℕ → ℕ) (u : ℤ → ℕ → Time) (z : ℤ → ℕ → ℤ)
        (F : ℤ → ℕ → Set ClockField),
        (∀ i, TestList P N (fun _ => full) s i om c₀ K₀ c x
          (lev i) (u i) (z i) (fun _ => univ) (F i)) ∧
        ∀ᵐ q ∂P, ∀ i : ℤ,
          opposite (priced (N q) t s A B a i) (priced (N q) t s A B a (i+1)) →
          (∀ y : ℤ, total (N q) t s A B a y ≤ total (N q) t s A B a i + (x : WithBot ℝ) ∧
            total (N q) t s A B a y ≤ total (N q) t s A B a (i+1) + (x : WithBot ℝ)) →
          fieldOf (N q) full ∉ failed s (fun _ => univ) (F i) →
          ∃ (j : Fin m) (e : ℤ), |e-i| ≤ (⌈C * R⌉₊ : ℤ) ∧
            ENNReal.ofReal (Real.exp (-(1.2 * ℓ * I b))) ≤
              P {y | weight (N q) t A B a x k s ≤
                charge (countsOf (redraw (band e w) (l j) (v j) (fieldOf (N q) full)
                  (fieldOf (N y) full))) t A B a ⌈4*b*ℓ⌉₊ R k X (s : ℝ)}) :
    moment P N t A B (k+1) x ≤
      ENNReal.ofReal (K * (1 + x)^K * Real.exp (K * x ^ (1 - lam))) *
        moment P N t A B k (K * x ^ (1 + ρ)) +
      Cell.FixedCount.tail (moment P N t A B (k+1)) J D c' (1 - om) x := by
  obtain ⟨hL₁,hL₂⟩ := rounded_mark hl hx hA
  have hR := hx.trans hxR.le
  have hI : 0 ≤ (ℓ : ℝ) * I b :=
    le_trans (Real.rpow_nonneg (zero_le_one.trans hx) (1/2 : ℝ)) hl.2.2.2.2.2.2.2.2.1
  have hz : 0 ≤ 1.2 * ℓ * I b := by
    rw [mul_assoc]
    exact mul_nonneg (by norm_num) hI
  refine scaled_step (k := k) (L := ⌈4*b*ℓ⌉₊) (K₀ := 2*C+3) (om := om) (D := D)
    (c := c') hp hs hc.1 t hAB.1 hAB.2.1 hl hx hA (zero_le_one.trans hR) hRp hL₂ hX
    (by linarith only [hC]) le_rfl hJ hK ?_
  intro a s hs₀ hst
  rcases le_or_gt (s : ℝ) R with hsR | hRs
  · refine le_trans ?_ le_self_add
    refine le_trans ?_ (le_mul_of_one_le_left bot_le (one_le_menu_budget hR hC hz))
    refine lintegral_mono_ae ?_
    filter_upwards [(depth_and_good hc.1).2] with q hn
    exact weight_end_le_charge hp hs hn hAB.1 hAB.2.1 hs₀ hst hsR hL₁ hxX a k
  obtain ⟨l,v,hlv,hvs,lev,u,z,F,htests,hw⟩ := win a s hRs hst
  have hε : ENNReal.ofReal (Real.exp (-(1.2 * ℓ * I b))) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have step := bad_menu (d := ⌈C*R⌉₊) hc hp hs hst hAB a ⌈4*b*ℓ⌉₊ R k X
    (fun i => band i w) l v hlv hvs hε ENNReal.ofReal_ne_top htests
    (fun i => hred s hs₀ hst a i (lev i) (u i) (z i) (F i) (htests i)) hw
  exact step.trans (add_le_add
    (mul_le_mul_left (menu_coeff (1.2 * ℓ * I b) hR hm (menu_offset hR hC)) _) le_rfl)

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

open Graphical
open Cell (ClockField fieldOf)
open Cell.Competition (countsOf)
open Cell.BoxRedraw (redraw)
open Cell.Redraw (TestList failed gate)
open BarTest (band)

/-- The menu is independent of the sample. The selected entry need not be
measurable. There are countably many possible switch locations. -/
lemma screen_menu {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hc : MarkedClocks 1 P N (fun _ => full))
    (hp : PathMaxima) (hs : ScoreMaxima) (hcut : CutLaw)
    {I : ℝ → ℝ} {ρ lam C₀ x b : ℝ} {w ℓ m : ℕ} {v C om d K₀ c : ℝ}
    {t s R : Time} {A B : Sources} (hAB : Separated A B)
    (hl : Cell.Slab.Lengths I ρ lam (10^7) C₀ x b w ℓ)
    (hv : 0 ≤ v) (hh : 296 ≤ x) (hℓ : x ≤ (ℓ:ℝ))
    (hR : R = x.toNNReal + (m:Time) * ℓ) (hRs : R < s) (hst : s ≤ t)
    (hsc : ∀ i : ℤ, Screen P N m s R ℓ i x w v b (I b) C om d K₀ c)
    (a : ℤ) (k : ℕ) :
      ∃ l v : Fin m → Time, (∀ j, l j ≤ v j) ∧ (∀ j, v j ≤ s) ∧
      ∃ (lev : ℤ → ℕ → ℕ) (u : ℤ → ℕ → Time) (z : ℤ → ℕ → ℤ)
        (F : ℤ → ℕ → Set ClockField),
        (∀ i, TestList P N (fun _ => full) s i om d K₀ c x
          (lev i) (u i) (z i) (fun _ => univ) (F i)) ∧
        ∀ᵐ q ∂P, ∀ i : ℤ,
          opposite (priced (N q) t s A B a i) (priced (N q) t s A B a (i+1)) →
          (∀ y : ℤ, total (N q) t s A B a y ≤ total (N q) t s A B a i + (x : WithBot ℝ) ∧
            total (N q) t s A B a y ≤ total (N q) t s A B a (i+1) + (x : WithBot ℝ)) →
          fieldOf (N q) full ∉ failed s (fun _ => univ) (F i) →
          ∃ (j : Fin m) (e : ℤ), |e-i| ≤ (⌈300 * (R:ℝ)⌉₊ : ℤ) ∧
            ENNReal.ofReal (Real.exp (-(1.2 * ℓ * I b))) ≤
              P {y | weight (N q) t A B a x k s ≤
                charge (countsOf (redraw (band e w) (l j) (v j) (fieldOf (N q) full)
                  (fieldOf (N y) full))) t A B a ⌈4*b*ℓ⌉₊ R k (1000 * ℓ) (s : ℝ)} := by
  let s₀ := s - x.toNNReal
  refine ⟨fun j => blockEnd s₀ ℓ (j.val+1),fun j => blockEnd s₀ ℓ j.val,
    fun j => blockEnd_anti _ _ (Nat.le_succ _),
    fun j => (show blockEnd s₀ ℓ j.val ≤ s₀ from tsub_le_self).trans tsub_le_self,?_⟩
  unfold Screen at hsc
  choose l u z F hT hg using hsc
  refine ⟨l,u,z,F,hT,?_⟩
  filter_upwards [(depth_and_good hc.1).2,ae_all_iff.mpr hg] with q hn hsq
  intro i hop tests hF
  obtain ⟨hm,H,hready⟩ := hsq i hF
  have hbig : 10^7*x ≤ b*((ℓ:Time):ℝ) := by simpa using hl.2.2.2.2.2.2.1
  have hwin := ready_menu hp hs hcut hn hAB hst rfl hR hRs hh
    (by simpa using hℓ) hl.2.2.2.2.1 hv hl.1 hl.2.1 hbig H hm hop tests hready k
  simpa only [NNReal.coe_natCast] using hwin

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

universe u

attribute [local instance] Sample.space Sample.prob

set_option maxHeartbeats 700000 in
lemma iterate (hp : PathMaxima) (hs : ScoreMaxima) (hcut : CutLaw)
    (hred : ReplayEstimate.{u}) (h6 : BarTests.{u}) (h5 : UprightGrowth.{u})
    (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ ∀ om : ℝ, 0 < om → om < lam/4 →
    ∃ K J D c H : ℝ, 1 ≤ K ∧ 0 < J ∧ 0 < D ∧ 0 < c ∧ 1 ≤ H ∧
    ∀ (X : Sample.{u}) (x : ℝ), H ≤ x →
      X.M (k+1) x ≤ ENNReal.ofReal (K * (1 + x)^K * Real.exp (K * x ^ (1 - lam))) *
        X.M k (K * x ^ (1 + ρ)) + Cell.FixedCount.tail (X.M (k+1)) J D c (1 - om) x := by
  obtain ⟨v,hv,hon⟩ := physical_speed h5
  obtain ⟨hsp,hseg,⟨I,hI,hret⟩,hcon⟩ := h6
  obtain ⟨lam,hlam,hlam',hl⟩ := site_supply hon hv hseg hcon hI hret hρ hρ'
    (A := 10^7) (by norm_num)
  refine ⟨lam,hlam,hlam',?_⟩
  intro om ho ho'
  have ho₄ : om < 1/4 := by linarith
  let p := 16/om+1
  have hp' : 16/om < p := lt_add_one _
  have hp0 := (show 0 ≤ 16/om by positivity).trans hp'.le
  obtain ⟨C₀,C,K,c,H,_,_,hK,hc,hH,hsite⟩ := hl om ho ho'
  obtain ⟨d,K₀,c₀,H',hd,hK₀,hc₀,_,htest⟩ := screen_supply hp hs hsp ho ho₄ hp' hK hc
  obtain ⟨J,D,c',hJ,hD,_,hc',hbound⟩ := hred om ho (by linarith) d K₀ c₀ hd hK₀ hc₀
  refine ⟨Absorb.stepBudget k (10^7) (2*300+3) (p+4) 1000 C₀,J,D,c',
    max 296 (max H H'), Absorb.stepBudget_one _ _ _ _ _ _, zero_lt_one.trans_le hJ,
    zero_lt_one.trans_le hD,hc',le_trans (by norm_num) (le_max_left _ _),?_⟩
  intro X x hx
  rw [max_le_iff, max_le_iff] at hx
  have hx1 := hH.trans hx.2.1
  obtain ⟨b,w,ℓ,hlen,hℓ,hℓ',htests⟩ := hsite x hx.2.1
  let m := ⌈x^p⌉₊
  obtain ⟨hm,hm'⟩ := GridRates.ceil_bounds hp0 hx1
  have hm1 : 1 ≤ (m:ℝ) := (Real.one_le_rpow hx1 hp0).trans hm
  let R : Time := x.toNNReal + (m:Time)*ℓ
  have hR : (R:ℝ) = x + m*(ℓ:ℝ) := by
    simp only [R, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast,
      Real.coe_toNNReal _ (zero_le_one.trans hx1)]
  have hxR : x < R := by
    rw [hR]
    exact lt_add_of_pos_right _ (mul_pos (zero_lt_one.trans_le hm1)
      (zero_lt_one.trans_le (hx1.trans hℓ)))
  have hRp : (R:ℝ) ≤ x^(p+4) := hR.trans_le
    (GridRates.radius hp0 (by linarith [hx.1]) hℓ' hm' (by positivity))
  have hmR : (m:ℝ) ≤ R := by
    rw [hR]
    exact (le_mul_of_one_le_right (Nat.cast_nonneg m) (hx1.trans hℓ)).trans
      (le_add_of_nonneg_left (zero_le_one.trans hx1))
  have hcX := mark_full X.hc
  refine menu_step (k := k) (C := 300) (om := om) (c₀ := d) (K₀ := K₀) (c := c₀)
    (E := 1000) (X := 1000*ℓ) hcX hp hs X.t X.sep hlen hx1 (by norm_num)
    hxR hRp hmR (by norm_num) (by linarith only [hx1,hℓ]) le_rfl
    (zero_le_one.trans hJ) le_rfl ?_ ?_
  · intro s hs₀ hst a i
    exact hbound X.Ω X.P X.N X.hc X.t s hs₀ hst X.A X.B X.sep a i k x hx1
  · intro a s hRs hst
    have hrs : R < s := hRs
    have hsc := htest (R := R) (m := m) (ℓ := (ℓ:Time)) hcX hx.1 hx.2.2
      (by simpa using hℓ) (by simpa using hℓ') hm hm' rfl hrs.le (htests X.Ω X.P X.N hcX)
    exact screen_menu hcX hp hs hcut X.sep hlen hv hx.1 hℓ rfl hrs hst hsc a k

end TetrominoDeposition.Sh.Upright.IntegerContacts

end
