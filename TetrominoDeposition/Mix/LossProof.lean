/-
Le Chen. L:mix-a46, the loss. On each of m panels the shortfall of L:mix-a9 holds near the
centre, and no cheap path leaves the box. All these tests are decreasing, so they hold
together with a probability that does not depend on the fraction. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.LossConfined
public import TetrominoDeposition.Mix.LiftSeen
public import TetrominoDeposition.Cell.AssociationClosure
public import TetrominoDeposition.Shells.ForceProof

public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix

open Graphical (Counts Time regular ring)
open Ages (Diagram)
open Ring.Confined (traceLine)

universe v

/-- No path from U on the ages (e, e+t] that costs at most K leaves J, as a test. -/
@[expose] def staysTest {S : Type*} [MeasurableSpace S] (X : Diagram S) (e t K : ℝ) (U J : Set ℤ) :
    Set Cell.ClockField :=
  allSeen (X.physical e) (X.physical t) fun _ y q V => y ∈ U → pathCost X t q ≤ K → V ⊆ J

section OneDiagram

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

lemma cost_anti (t : ℝ) {q q' : ℤ} (h : q ≤ q') : pathCost X t q' ≤ pathCost X t q := by
  have : X.d * q ≤ X.d * q' :=
    mul_le_mul_of_nonneg_left (Int.cast_le.2 h) (Real.sqrt_nonneg _)
  simp only [pathCost]
  linarith

lemma stays_down (e t K : ℝ) (U J : Set ℤ) :
    Cell.MonotoneByInsertion X.law X.α (fun ω => Cell.fieldOf (X.N ω) (X.B ω)) false
      (staysTest X e t K U J) :=
  allSeen_down X.clocks _ _ fun _ _ _ _ _ h hQ hy hK => hQ hy ((cost_anti X t h).trans hK)

/-- The outputs within a A² of z are covered by the bins of E:mix-41 around the centres z + j A². -/
lemma centre_near {a A z : ℝ} {x : ℤ} (hA : 0 < A) (hx : |(x:ℝ) - z| ≤ a * A ^ 2) :
    ∃ j ∈ Finset.Icc (-⌈a⌉) ⌈a⌉, |(x:ℝ) - (z + (j:ℝ) * A ^ 2)| ≤ A ^ 2 := by
  have hA2 : 0 < A ^ 2 := by positivity
  let r := ((x:ℝ) - z) / A ^ 2
  have hr : |r| ≤ a := by
    rw [abs_div, abs_of_pos hA2]
    exact (div_le_iff₀ hA2).2 hx
  have hxr : (x:ℝ) - z = r * A ^ 2 := (div_mul_cancel₀ _ hA2.ne').symm
  have hj := abs_le.1 (abs_sub_round r)
  have hr' := abs_le.1 hr
  have hc := Int.le_ceil a
  refine ⟨round r, Finset.mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
  · have : (-⌈a⌉ : ℝ) - 1 < round r := by linarith
    have : -⌈a⌉ - 1 < round r := by exact_mod_cast this
    omega
  · have : (round r : ℝ) < ⌈a⌉ + 1 := by linarith
    have : round r < ⌈a⌉ + 1 := by exact_mod_cast this
    omega
  · have e₁ : (x:ℝ) - (z + (round r : ℝ) * A ^ 2) = (r - round r) * A ^ 2 := by linarith
    rw [e₁, abs_mul, abs_of_pos hA2]
    have : |r - round r| ≤ 1 := (abs_sub_round r).trans (by norm_num)
    nlinarith

end OneDiagram

/-- With probability at least 1 - ε no cheap path from the start set leaves a box whose width does
not depend on the fraction. -/
theorem stays_likely (hmot : UniformMotion.{v}) {a H ε : ℝ} (ha : 0 < a) (hH : 0 < H)
    (hε : 0 < ε) : ∃ D t₁ : ℝ, 0 < D ∧ 1 ≤ t₁ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (t A : ℝ), t₁ ≤ t → IsScale X t A →
        ∀ e z : ℝ, 0 ≤ e → ∀ J : Set ℤ, sitesNear z (D * A ^ 2) ⊆ J →
          1 - ε ≤ X.law.real {ω | Cell.fieldOf (X.N ω) (X.B ω) ∈
            staysTest X e t (H * A) (sitesNear z (a * A ^ 2)) J} := by
  obtain ⟨_, c, F, σ, t₀, -, -, hc, hF, hσ, ht₀, hmot⟩ := hmot
  let I : Finset ℤ := Finset.Icc (-⌈a⌉) ⌈a⌉
  have hI : (0:ℝ) < I.card := by
    have h0 : 0 ≤ ⌈a⌉ := Int.ceil_nonneg ha.le
    exact_mod_cast Finset.card_pos.2 ⟨0, Finset.mem_Icc.2 ⟨by omega, h0⟩⟩
  let u : ℝ := I.card * F / ε
  have hu : 0 < u := by positivity
  let h : ℝ := u / σ
  have hh : 0 < h := div_pos hu hσ
  have hsmall : I.card * (F * Real.exp (-(σ * h))) ≤ ε := by
    have e₁ : σ * h = u := mul_div_cancel₀ u hσ.ne'
    have e₂ : I.card * (F * Real.exp (-(σ * h))) = ε * (u * Real.exp (-u)) := by
      have e₄ : I.card * F = ε * u := (mul_div_cancel₀ _ hε.ne').symm
      rw [e₁, ← mul_assoc, e₄, mul_assoc]
    have e₃ : u * Real.exp (-u) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos u)]
      linarith [Real.add_one_le_exp u]
    rw [e₂]
    exact mul_le_of_le_one_right hε.le e₃
  refine ⟨a + (h + H) / c, t₀, by positivity, ht₀, ?_⟩
  intro S _ X t A ht hA e z he J hJ
  have hA0 : 0 < A := zero_lt_one.trans_le hA.1
  have ht0 : 0 ≤ t := zero_le_one.trans (ht₀.trans ht)
  choose G hG hZ using fun j : ℤ => hmot S X t A ht hA e (z + (j:ℝ) * A ^ 2) he
  have hfield : Measurable fun ω => Cell.fieldOf (X.N ω) (X.B ω) := Cell.clocks_meas X.clocks
  let E := {ω | Cell.fieldOf (X.N ω) (X.B ω) ∈
    staysTest X e t (H * A) (sitesNear z (a * A ^ 2)) J}
  have hE : MeasurableSet E := hfield (allSeen_meas _ _ _)
  have hbad : X.law.real Eᶜ ≤ ε := by
    calc X.law.real Eᶜ ≤ X.law.real (⋃ j ∈ I, {ω | h < G j (slabRecord X e t ω)}) := by
          refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
          filter_upwards [regular_all X, quiet_all X (X.physical e),
            ae_all_iff.2 fun j => (hZ j).2.2] with ω hn hq hω hout
          by_contra hin
          refine hout ((allSeen_read hn).2 fun y x q V hr hx hK => ?_)
          rw [← X.physical_add he ht0] at hr
          obtain ⟨j, hj, hxj⟩ := centre_near hA0 hx
          have hle : G j (slabRecord X e t ω) ≤ h := by
            by_contra hlt
            exact hin (mem_biUnion hj (not_le.1 hlt))
          have hp : pieceOn X e (Ioc (X.physical e) (X.physical (e + t))) x y q V ω :=
            (Ring.Box.segment_ordinary _ _ _ _ _ _ _ _).2 hr
          intro p hpV
          refine hJ ?_
          have h₁ := cheap_confined X hn hq he ht0 hA0 hc
            (fun cs y' q' hcs l hl p' hs =>
              ((hω j cs y' x q' hcs hxj).1 l hl false p' hs).trans hle)
            ⟨Ioo_subset_Ioc_self, Ioc_subset_Icc_self⟩ hp hK hpV
          rw [mul_div_cancel_right₀ _ hA0.ne'] at h₁
          change |(p:ℝ) - z| ≤ (a + (h + H) / c) * A ^ 2
          have hx' : |(x:ℝ) - z| ≤ a * A ^ 2 := hx
          linarith [abs_sub_le (p:ℝ) x z]
      _ ≤ ∑ j ∈ I, X.law.real {ω | h < G j (slabRecord X e t ω)} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ I, F * Real.exp (-(σ * h)) := Finset.sum_le_sum fun j _ => (hZ j).2.1 h hh.le
      _ ≤ ε := by rw [Finset.sum_const, nsmul_eq_mul]; exact hsmall
  rw [probReal_compl_eq_one_sub hE] at hbad
  change 1 - ε ≤ X.law.real E
  linarith

/-- **L:mix-a46, the loss.** -/
theorem boxLossSupply : BoxLossSupply.{v} := by
  intro hscale hratio hshort hmot a H ha hH
  obtain ⟨_, _, s₁, -, -, hs₁, hscale⟩ := hscale
  obtain ⟨_, b, R, s₂, -, -, hb, hR, hs₂, hratio⟩ := hratio
  obtain ⟨δ, η, s₀, hδ, hη, hs₀, hshort⟩ := hshort
  obtain ⟨m, hm1, hm⟩ := Shells.ForceProof.pieces_enough (L := H * R) (hb.trans (by norm_num)) hδ
  have hm1' : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have hm0 : (0:ℝ) < m := zero_lt_one.trans_le hm1'
  obtain ⟨D, s₃, hD, hs₃, hstay⟩ :=
    stays_likely hmot ha hH (show (0:ℝ) < 1 / 2 by norm_num)
  have hD' : 1 ≤ D * m + 1 := by nlinarith
  obtain ⟨p, hp, hshort⟩ := hshort (D * m + 1) hD'
  let s' := max (max s₀ s₁) (max s₂ s₃)
  have hs' : 1 ≤ s' := hs₀.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨1 / 2 * p ^ m, m * s', by positivity, by nlinarith, ?_⟩
  intro S _ X t A ht hA e z he
  let s := t / m
  have hms : (m:ℝ) * s = t := mul_div_cancel₀ t hm0.ne'
  have hs : s' ≤ s := (le_div_iff₀' hm0).2 ht
  have hsp : 0 < s := (zero_lt_one.trans_le hs').trans_le hs
  have hst : s ≤ t := by rw [← hms]; exact le_mul_of_one_le_left hsp.le hm1'
  have ht0 : 0 ≤ t := hsp.le.trans hst
  have hle₀ : s₀ ≤ s := ((le_max_left _ _).trans (le_max_left _ _)).trans hs
  have hle₁ : s₁ ≤ s := ((le_max_right _ _).trans (le_max_left _ _)).trans hs
  have hle₂ : s₂ ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have hle₃ : s₃ ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hs
  obtain ⟨B, hB, -⟩ := (hscale S X s hle₁).1
  have hA0 : 0 < A := zero_lt_one.trans_le hA.1
  have hB0 : 0 < B := zero_lt_one.trans_le hB.1
  have hquot : t / s = m := by rw [← hms]; field_simp
  obtain ⟨-, hAB, hroot⟩ := hratio S X s t B A hle₂ hst hB hA
  rw [hquot, div_le_iff₀ hB0] at hAB hroot
  have hsq : A ^ 2 ≤ m * B ^ 2 := by
    calc A ^ 2 ≤ (Real.sqrt m * B) ^ 2 := by gcongr
      _ = m * B ^ 2 := by rw [mul_pow, Real.sq_sqrt hm0.le]
  have hK : H * A < m * (δ * B) := by
    calc H * A ≤ H * (R * (m:ℝ) ^ b * B) := by gcongr
      _ = H * R * (m:ℝ) ^ b * B := by ring
      _ < δ * m * B := by gcongr
      _ = m * (δ * B) := by ring
  let z₀ : ℤ := round z
  let U := sitesNear z (a * A ^ 2)
  let J := sitesNear (z₀:ℝ) ((D * m + 1) * B ^ 2)
  have hJ : sitesNear z (D * A ^ 2) ⊆ J := by
    intro i hi
    have h₁ : |(i:ℝ) - z| ≤ D * A ^ 2 := hi
    have h₂ : |z - z₀| ≤ 1 / 2 := abs_sub_round z
    have h₃ : D * A ^ 2 ≤ D * (m * B ^ 2) := by gcongr
    have h₄ : 1 ≤ B ^ 2 := one_le_pow₀ hB.1
    change |(i:ℝ) - z₀| ≤ (D * m + 1) * B ^ 2
    linarith [abs_sub_le (i:ℝ) z z₀]
  refine ⟨⟨_, loss_reads X he ht0 U⟩, ?_⟩
  let T : Option (Fin m) → Set Cell.ClockField := fun o => o.elim (staysTest X e t (H * A) U J)
    fun j => allPaths (X.physical (e + (j:ℕ) * s)) (X.physical s) fun x y q =>
      |(y:ℝ) - z₀| ≤ (D * m + 1) * B ^ 2 →
        X.d * q - X.drift * s - s * X.speed 0 + η * |(x:ℝ) - y| / B ≤ -(δ * B)
  have hej (j : ℕ) : 0 ≤ e + j * s := by positivity
  have hread (j : ℕ) := shortfall_reads X (A := B) (δ := δ) (η := η) (D := D * m + 1) (z := z₀)
    (hej j) hsp.le
  have hassoc := (Cell.association X.α S X.law X.N X.B X.clocks).2 (Option (Fin m)) false T
    (by rintro (_ | j)
        · exact allSeen_meas _ _ _
        · exact (hread j).1)
    (by rintro (_ | j)
        · exact stays_down X e t (H * A) U J
        · exact (hread j).2.2)
  rw [Fintype.prod_option] at hassoc
  have hprod : 1 / 2 * p ^ m ≤ X.law.real {ω | Cell.fieldOf (X.N ω) (X.B ω) ∈ T none} *
      ∏ j : Fin m, X.law.real {ω | Cell.fieldOf (X.N ω) (X.B ω) ∈ T (some j)} := by
    refine mul_le_mul ((show (1:ℝ) / 2 ≤ 1 - 1 / 2 by norm_num).trans
      (hstay S X t A (hle₃.trans hst) hA e z he J hJ)) ?_ (by positivity)
      measureReal_nonneg
    calc p ^ m = ∏ _j : Fin m, p := by simp
      _ ≤ ∏ j : Fin m, X.law.real {ω | Cell.fieldOf (X.N ω) (X.B ω) ∈ T (some j)} := by
        gcongr with j
        refine (hshort S X s B hle₀ hB (e + (j:ℕ) * s) z₀ (hej j)).2.trans (le_of_eq ?_)
        exact measureReal_congr ((hread j).2.1.mono fun ω hω => hω)
  refine (hprod.trans hassoc).trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [Cell.search_event X.clocks.1, quiet_all X (X.physical e),
    ae_all_iff.2 fun j : ℕ => (hread j).2.1] with ω hn hq hω hall
  have hloss := loss_panels X (U := U) (m := m) (K := H * A) hn.1 hq he hsp.le hB0.le hη.le
    (fun j hj => (hω j).2 (hall (some ⟨j, hj⟩))) (by
      rw [hms]
      intro w hw x hx y q V hr hc
      obtain ⟨q', hqq, hr'⟩ := piece_close X hn.1.1 hq hw hr
      have hconf := (allSeen_read hn.1.1).1 (hall none) y x q' V
      rw [← X.physical_add he ht0] at hconf
      exact hconf hr' hx ((cost_anti X t hqq).trans hc)) hK
  rw [hms] at hloss
  exact hloss

end TetrominoDeposition.Mix
