/-
Le Chen. Combine the two cut estimates and the scalar budget. Book, Chapter 20
(E:sh-contacts-11).
-/
module

public import TetrominoDeposition.Sh.AnchorTestsTarget
public import TetrominoDeposition.Sh.Contacts.BadMenu
public import TetrominoDeposition.Sh.Contacts.BadBudget
public import TetrominoDeposition.Sh.Contacts.EndMark
public import TetrominoDeposition.Sh.Contacts.AccumulateScaled

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical
open Cell (ClockField fieldOf)
open Cell.Competition (countsOf)
open Cell.BoxRedraw (redraw)
open Cell.Redraw (TestList failed gate)
open AnchorTest (band)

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

end TetrominoDeposition.Sh.Contacts
