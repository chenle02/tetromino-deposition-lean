/-
Le Chen. Pure finite-sum identities for the E and S launch maxima differences against the
price integral on I_o.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.ArrPair

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

lemma E_pair_out_true {dA dJ : ℤ → WithBot ℝ} {bp : ℝ} {y : ℤ}
    (hOrd : LabelOrd (labOf dA dJ bp)) (ht : labOf dA dJ bp y = some true)
    (hno : labOf dA dJ bp (y + 1) ≠ some false) (hyF : fOf dA dJ bp y ≠ ⊥) :
    PriceSample.launchArr (y - 1)
      (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp)) =
      PriceSample.shiftArr (PriceSample.launchArr y (fOf dA dJ bp))
        (PriceSample.launchLab y (fOf dA dJ bp) (labOf dA dJ bp)) := by
  have hnf_lab1 : labOf dA dJ bp (y - 1) ≠ some false := lab_not_false_left hOrd ht
  have hnf_lab2 : labOf dA dJ bp (y - 2) ≠ some false := by
    intro hf'
    exact hOrd (y - 2) y (by omega) hf' ht
  have hPzm : PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp) (y - 1) =
      fOf dA dJ bp y := P_eq_F_of_true hOrd ht
  have hyx : (y - 1 : ℤ) + 1 = y := by ring
  have hLzm : PriceSample.launchLab y (fOf dA dJ bp) (labOf dA dJ bp) (y - 1) =
      some true := L1_at_zm1_is_true hOrd ht
  have hLz : PriceSample.launchLab y (fOf dA dJ bp) (labOf dA dJ bp) y = some true := by
    rw [launchLab_at, ht]
  funext x
  by_cases hx1 : x = y - 2
  · have hL : PriceSample.launchArr (y - 1) (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp)) x =
        max (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp) x) (fOf dA dJ bp y) := by
      have hne := launchArr_ne_of_ne (a := y - 1) (y := x)
        (by omega) (Or.inl (by omega))
        (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp))
      rw [hne, hPzm]
    rw [hL]
    conv_rhs => rw [shiftArr_slots]
    have hxs : x + 1 = y - 1 := by omega
    have hL2 : PriceSample.launchLab y (fOf dA dJ bp) (labOf dA dJ bp) (x + 1) = some true := by
      rw [hxs]; exact hLzm
    rw [ite_eq_left hL2]
    have hG1 : PriceSample.launchArr y (fOf dA dJ bp) (x + 1) =
        max (fOf dA dJ bp (y - 1)) (fOf dA dJ bp y) := by
      rw [hxs]
      exact launchArr_left y (fOf dA dJ bp)
    rw [hG1]
    have hL1 : PriceSample.launchLab y (fOf dA dJ bp) (labOf dA dJ bp) x = labOf dA dJ bp x :=
      launchLab_far _ _ (by omega) (by omega)
    have hgx : PriceSample.launchArr y (fOf dA dJ bp) x = fOf dA dJ bp x :=
      launchArr_far (by omega) (by omega) (by omega) _
    rw [hL1, hgx]
    conv_lhs => lhs; rw [shiftArr_slots]
    by_cases h1 : labOf dA dJ bp (y - 1) = some true
    · simp only [hxs, h1, reduceIte]
      ac_rfl
    · have hnone : labOf dA dJ bp (y - 1) = none := lab_ne_true_of_not_true h1 hnf_lab1
      have hfb : fOf dA dJ bp (y - 1) = ⊥ := fOf_eq_bot_of_lab_none hnone
      simp only [hxs, h1, reduceIte, hfb]
      ac_rfl
  · by_cases hx2 : x = y - 1
    · have hL : PriceSample.launchArr (y - 1) (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp)) x =
          fOf dA dJ bp y + 1 := by
        rw [hx2, launchArr_at, hPzm]
      rw [hL, hx2]
      conv_rhs => rw [shiftArr_slots]
      rw [hyx]
      rw [ite_eq_left hLzm, ite_eq_left hLz]
      have hG2 : PriceSample.launchArr y (fOf dA dJ bp) y = fOf dA dJ bp y + 1 := launchArr_at y _
      rw [hG2]
      simp
    · by_cases hx3 : x = y
      · have hL : PriceSample.launchArr (y - 1) (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp)) x =
            max (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp) y) (fOf dA dJ bp y) := by
          have hne := launchArr_ne_of_ne (a := y - 1) (y := x) (by omega) (Or.inr (by omega))
            (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp))
          rw [hne, hPzm, hx3]
        rw [hL, hx3]
        conv_rhs => rw [shiftArr_slots]
        conv_lhs => lhs; rw [shiftArr_slots]
        rw [ite_eq_left ht, ite_eq_left hLz]
        by_cases hl2 : labOf dA dJ bp (y + 1) = some true
        · have hL2 : PriceSample.launchLab y (fOf dA dJ bp) (labOf dA dJ bp) (y + 1) = some true := by
            rw [launchLab_right]
            by_cases hlt : fOf dA dJ bp (y + 1) < fOf dA dJ bp y
            · rw [ite_eq_left hlt, ht]
            · rw [ite_eq_right hlt, hl2]
          rw [hL2, ite_eq_left hl2]
          have hG : PriceSample.launchArr y (fOf dA dJ bp) (y + 1) =
              max (fOf dA dJ bp (y + 1)) (fOf dA dJ bp y) := launchArr_right y _
          rw [hG]
          simp only [reduceIte]; ac_rfl
        · have hnone : labOf dA dJ bp (y + 1) = none := lab_ne_true_of_not_true hl2 hno
          have hfb : fOf dA dJ bp (y + 1) = ⊥ := fOf_eq_bot_of_lab_none hnone
          have hlt : fOf dA dJ bp (y + 1) < fOf dA dJ bp y := by
            rw [hfb]; exact lt_of_le_of_ne bot_le (Ne.symm hyF)
          have hL2 : PriceSample.launchLab y (fOf dA dJ bp) (labOf dA dJ bp) (y + 1) = some true := by
            rw [launchLab_right, ite_eq_left hlt, ht]
          rw [hL2, ite_eq_right hl2]
          have hG : PriceSample.launchArr y (fOf dA dJ bp) (y + 1) =
              max (fOf dA dJ bp (y + 1)) (fOf dA dJ bp y) := launchArr_right y _
          rw [hG, hfb]
          simp
      · by_cases hx4 : x = y + 1
        · have hL : PriceSample.launchArr (y - 1) (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp)) x =
              PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp) x :=
            launchArr_far (by omega) (by omega) (by omega) _
          rw [hL, hx4]
          conv_rhs => rw [shiftArr_slots]
          conv_lhs => rw [shiftArr_slots]
          have hxs : (y + 1 : ℤ) + 1 = y + 2 := by ring
          simp only [hxs]
          by_cases hl2 : labOf dA dJ bp (y + 1) = some true
          · have hL2 : PriceSample.launchLab y (fOf dA dJ bp) (labOf dA dJ bp) (y + 1) = some true := by
              rw [launchLab_right]
              by_cases hlt : fOf dA dJ bp (y + 1) < fOf dA dJ bp y
              · rw [ite_eq_left hlt, ht]
              · rw [ite_eq_right hlt, hl2]
            have hG : PriceSample.launchArr y (fOf dA dJ bp) (y + 1) =
                max (fOf dA dJ bp (y + 1)) (fOf dA dJ bp y) := launchArr_right y _
            have hLzp2 : PriceSample.launchLab y (fOf dA dJ bp) (labOf dA dJ bp) (y + 2) =
                labOf dA dJ bp (y + 2) := launchLab_far _ _ (by omega) (by omega)
            have hGzp2 : PriceSample.launchArr y (fOf dA dJ bp) (y + 2) = fOf dA dJ bp (y + 2) :=
              launchArr_far (by omega) (by omega) (by omega) _
            simp [hl2, hL2, hLzp2, hGzp2]
          · have hnone : labOf dA dJ bp (y + 1) = none := lab_ne_true_of_not_true hl2 hno
            have hfb : fOf dA dJ bp (y + 1) = ⊥ := fOf_eq_bot_of_lab_none hnone
            have hlt : fOf dA dJ bp (y + 1) < fOf dA dJ bp y := by
              rw [hfb]; exact lt_of_le_of_ne bot_le (Ne.symm hyF)
            have hL2 : PriceSample.launchLab y (fOf dA dJ bp) (labOf dA dJ bp) (y + 1) = some true := by
              rw [launchLab_right, ite_eq_left hlt, ht]
            have hG : PriceSample.launchArr y (fOf dA dJ bp) (y + 1) =
                max (fOf dA dJ bp (y + 1)) (fOf dA dJ bp y) := launchArr_right y _
            have hLzp2 : PriceSample.launchLab y (fOf dA dJ bp) (labOf dA dJ bp) (y + 2) =
                labOf dA dJ bp (y + 2) := launchLab_far _ _ (by omega) (by omega)
            have hGzp2 : PriceSample.launchArr y (fOf dA dJ bp) (y + 2) = fOf dA dJ bp (y + 2) :=
              launchArr_far (by omega) (by omega) (by omega) _
            simp [hl2, hL2, hLzp2, hGzp2, hfb]
        · have hL : PriceSample.launchArr (y - 1) (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp)) x =
              PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp) x :=
            launchArr_far (by omega) (by omega) (by omega) _
          rw [hL]
          exact (shiftArr_congr_at
            (launchArr_far (a := y) (y := x) (by omega) (by omega) (by omega) _)
            (launchArr_far (a := y) (y := x + 1) (by omega) (by omega) (by omega) _)
            (launchLab_far (a := y) (y := x) _ _ (by omega) (by omega))
            (launchLab_far (a := y) (y := x + 1) _ _ (by omega) (by omega))).symm

lemma E_pair_out_false {dA dJ : ℤ → WithBot ℝ} {bp : ℝ} {y : ℤ}
    (hOrd : LabelOrd (labOf dA dJ bp)) (hf : labOf dA dJ bp y = some false)
    (hno : labOf dA dJ bp (y - 1) ≠ some true) (_hyF : fOf dA dJ bp y ≠ ⊥) :
    PriceSample.launchArr y
      (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp)) =
      PriceSample.shiftArr (PriceSample.launchArr y (fOf dA dJ bp))
        (PriceSample.launchLab y (fOf dA dJ bp) (labOf dA dJ bp)) := by
  have hnt1 : labOf dA dJ bp (y + 1) ≠ some true := lab_not_true_right hOrd hf
  have hnt2 : labOf dA dJ bp (y + 2) ≠ some true := by
    intro h2
    exact hOrd y (y + 2) (by omega) hf h2
  have hnf1 : labOf dA dJ bp (y - 1) ≠ some true := hno
  have hPyp : PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp) y =
      fOf dA dJ bp y := P_eq_F_of_false hOrd hf
  funext x
  by_cases hx1 : x = y - 2
  · have hL : PriceSample.launchArr y (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp)) x =
        PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp) x :=
      launchArr_far (by omega) (by omega) (by omega) _
    rw [hL]
    conv_rhs => rw [shiftArr_slots]
    have hxs : x + 1 = y - 1 := by omega
    have hL1 : PriceSample.launchLab y (fOf dA dJ bp) (labOf dA dJ bp) x = labOf dA dJ bp x :=
      launchLab_far _ _ (by omega) (by omega)
    have hG1 : PriceSample.launchArr y (fOf dA dJ bp) x = fOf dA dJ bp x :=
      launchArr_far (by omega) (by omega) (by omega) _
    have hL2 : PriceSample.launchLab y (fOf dA dJ bp) (labOf dA dJ bp) (x + 1) ≠ some true := by
      rw [hxs, launchLab_left]
      by_cases hlt : fOf dA dJ bp (y - 1) < fOf dA dJ bp y
      · rw [ite_eq_left hlt, hf]; simp
      · rw [ite_eq_right hlt]; exact hno
    rw [hL1, hG1, ite_eq_right hL2]
    conv_lhs => rw [shiftArr_slots]
    have hl2 : labOf dA dJ bp (x + 1) ≠ some true := by rw [hxs]; exact hno
    rw [ite_eq_right hl2]
  · by_cases hx2 : x = y - 1
    · have hL : PriceSample.launchArr y (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp)) x =
          max (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp) x) (fOf dA dJ bp y) := by
        have hne := launchArr_ne_of_ne (a := y) (y := x) (by omega) (Or.inl (by omega))
          (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp))
        rw [hne, hPyp]
      rw [hL]
      conv_rhs => rw [shiftArr_slots]
      have hxs : x + 1 = y := by omega
      have hL1 : PriceSample.launchLab y (fOf dA dJ bp) (labOf dA dJ bp) x ≠ some true := by
        rw [hx2, launchLab_left]
        by_cases hlt : fOf dA dJ bp (y - 1) < fOf dA dJ bp y
        · rw [ite_eq_left hlt, hf]; simp
        · rw [ite_eq_right hlt]; exact hno
      rw [ite_eq_right hL1]
      have hG1 : PriceSample.launchArr y (fOf dA dJ bp) x =
          max (fOf dA dJ bp x) (fOf dA dJ bp y) :=
        launchArr_ne_of_ne (by omega) (Or.inl (by omega)) _
      rw [hG1]
      have hL2 : PriceSample.launchLab y (fOf dA dJ bp) (labOf dA dJ bp) (x + 1) ≠ some true := by
        rw [hxs, launchLab_at, hf]; simp
      rw [ite_eq_right hL2]
      conv_lhs => lhs; rw [shiftArr_slots]
      have hl1 : labOf dA dJ bp x ≠ some true := by rw [hx2]; exact hno
      have hl2 : labOf dA dJ bp (x + 1) ≠ some true := by rw [hxs, hf]; simp
      rw [ite_eq_right hl1, ite_eq_right hl2]
      simp
    · by_cases hx3 : x = y
      · have hL : PriceSample.launchArr y (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp)) x =
            fOf dA dJ bp y + 1 := by
          rw [hx3, launchArr_at, hPyp]
        rw [hL, hx3]
        conv_rhs => rw [shiftArr_slots]
        have hL1 : PriceSample.launchLab y (fOf dA dJ bp) (labOf dA dJ bp) y ≠ some true := by
          rw [launchLab_at, hf]; simp
        have hL2 : PriceSample.launchLab y (fOf dA dJ bp) (labOf dA dJ bp) (y + 1) ≠ some true := by
          rw [launchLab_right]
          by_cases hlt : fOf dA dJ bp (y + 1) < fOf dA dJ bp y
          · rw [ite_eq_left hlt, hf]; simp
          · rw [ite_eq_right hlt]; exact hnt1
        rw [ite_eq_right hL1, ite_eq_right hL2]
        have hG1 : PriceSample.launchArr y (fOf dA dJ bp) y = fOf dA dJ bp y + 1 := launchArr_at y _
        rw [hG1]
        simp
      · by_cases hx4 : x = y + 1
        · have hL : PriceSample.launchArr y (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp)) x =
              max (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp) x) (fOf dA dJ bp y) := by
            have hne := launchArr_ne_of_ne (a := y) (y := x) (by omega) (Or.inr (by omega))
              (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp))
            rw [hne, hPyp]
          rw [hL]
          conv_rhs => rw [shiftArr_slots]
          have hxs : x + 1 = y + 2 := by omega
          have hL1 : PriceSample.launchLab y (fOf dA dJ bp) (labOf dA dJ bp) x ≠ some true := by
            rw [hx4, launchLab_right]
            by_cases hlt : fOf dA dJ bp (y + 1) < fOf dA dJ bp y
            · rw [ite_eq_left hlt, hf]; simp
            · rw [ite_eq_right hlt]; exact hnt1
          rw [ite_eq_right hL1]
          have hG1 : PriceSample.launchArr y (fOf dA dJ bp) x =
              max (fOf dA dJ bp (y + 1)) (fOf dA dJ bp y) := by
            rw [hx4]
            exact launchArr_right y _
          have hL2 : PriceSample.launchLab y (fOf dA dJ bp) (labOf dA dJ bp) (x + 1) ≠ some true := by
            rw [hxs]
            have hl := launchLab_far (a := y) (y := y + 2) (fOf dA dJ bp) (labOf dA dJ bp) (by omega) (by omega)
            rw [hl]; exact hnt2
          rw [ite_eq_right hL2]
          conv_lhs => lhs; rw [shiftArr_slots]
          have hl1 : labOf dA dJ bp x ≠ some true := by rw [hx4]; exact hnt1
          have hl2 : labOf dA dJ bp (x + 1) ≠ some true := by rw [hxs]; exact hnt2
          have hfx : fOf dA dJ bp x = fOf dA dJ bp (y + 1) := by rw [hx4]
          rw [ite_eq_right hl1, ite_eq_right hl2, hfx]
          simp [hG1]
        · have hL : PriceSample.launchArr y (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp)) x =
              PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp) x :=
            launchArr_far (by omega) (by omega) (by omega) _
          rw [hL]
          exact (shiftArr_congr_at
            (launchArr_far (a := y) (y := x) (by omega) (by omega) (by omega) _)
            (launchArr_far (a := y) (y := x + 1) (by omega) (by omega) (by omega) _)
            (launchLab_far (a := y) (y := x) _ _ (by omega) (by omega))
            (launchLab_far (a := y) (y := x + 1) _ _ (by omega) (by omega))).symm

lemma gSup_congr {F G H : ℤ → WithBot ℝ} (h : F = G) : gSup F H = gSup G H := by
  unfold gSup
  rw [h]

lemma kBotJ_eq_gSup_of_P_bot {m : Bool} {ell : ℤ} {F H : ℤ → WithBot ℝ}
    {lab : ℤ → Option Bool} (hP : PriceSample.shiftArr F lab ell = ⊥) :
    kBotJ m ell F H lab = gSup (PriceSample.shiftArr F lab) H := by
  unfold kBotJ
  apply gSup_congr
  exact jUp_self_of_bot hP

lemma gvBot_eq_gSup_of_f_bot {m : Bool} {y : ℤ} {F H : ℤ → WithBot ℝ}
    {lab : ℤ → Option Bool} (hF : F y = ⊥) :
    gvBot m y F H lab = gSup (PriceSample.shiftArr F lab) H := by
  cases m with
  | true =>
    unfold gvBot
    rw [ite_eq_left rfl]
    apply gSup_congr
    rw [launchArr_self_of_bot hF, launchLab_self_of_bot hF]
  | false =>
    unfold gvBot
    rw [ite_eq_right (by simp : ¬ ((false : Bool) = true))]
    apply gSup_congr
    rw [stayUp_self_of_bot hF]

lemma unbotD_max_of_ne {a b : WithBot ℝ} (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    WithBot.unbotD 0 (max a b) = max (WithBot.unbotD 0 a) (WithBot.unbotD 0 b) := by
  cases a with
  | bot => simp at ha
  | coe x =>
    cases b with
    | bot => simp at hb
    | coe y =>
      rw [← WithBot.coe_max]
      simp only [WithBot.unbotD_coe]

lemma unbotD_add_of_ne {a b : WithBot ℝ} (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    WithBot.unbotD 0 (a + b) = WithBot.unbotD 0 a + WithBot.unbotD 0 b := by
  cases a with
  | bot => simp at ha
  | coe x =>
    cases b with
    | bot => simp at hb
    | coe y =>
      rw [← WithBot.coe_add]
      simp only [WithBot.unbotD_coe]

lemma unbotD_min_of_ne {a b : WithBot ℝ} (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    WithBot.unbotD 0 (min a b) = min (WithBot.unbotD 0 a) (WithBot.unbotD 0 b) := by
  cases a with
  | bot => simp at ha
  | coe x =>
    cases b with
    | bot => simp at hb
    | coe y =>
      rw [← WithBot.coe_min]
      simp only [WithBot.unbotD_coe]

lemma wb_max_sub_right (ra rb : ℝ) : max ra rb - rb = max (ra - rb) 0 := by
  by_cases h : ra ≤ rb
  · have h1 : max ra rb = rb := max_eq_right h
    have h2 : max (ra - rb) 0 = 0 := max_eq_right (by linarith)
    rw [h1, h2, sub_self]
  · have h' : rb ≤ ra := le_of_not_ge h
    have h1 : max ra rb = ra := max_eq_left h'
    have h2 : max (ra - rb) 0 = ra - rb := max_eq_left (by linarith)
    rw [h1, h2]

lemma reindex_sum_sub {kr gr : ℤ → ℝ} {G0 : ℝ} {img : ℤ → ℤ}
    {Fset Pset S : Finset ℤ}
    (hPsub : Pset ⊆ S) (hFsub : Fset ⊆ S)
    (hkr_out : ∀ x ∈ S, x ∉ Pset → kr x = G0)
    (hgr_out : ∀ y ∈ S, y ∉ Fset → gr y = G0)
    (himg : Fset.image img = Pset)
    (hinj : Set.InjOn img (Fset : Set ℤ)) :
    (∑ x ∈ S, (kr x - G0)) - (∑ y ∈ S, (gr y - G0)) =
      ∑ y ∈ Fset, (kr (img y) - gr y) := by
  classical
  have h1 := Finset.sum_subset hPsub
    (fun x hx hxp => sub_eq_zero.mpr (hkr_out x hx hxp))
  have h3 := Finset.sum_subset hFsub
    (fun y hy hyf => sub_eq_zero.mpr (hgr_out y hy hyf))
  have h2 := Finset.sum_image (f := fun ell => kr ell - G0) (g := img) (s := Fset) hinj
  rw [himg] at h2
  calc
    _ = (∑ x ∈ Pset, (kr x - G0)) - (∑ y ∈ Fset, (gr y - G0)) := by rw [h1, h3]
    _ = (∑ y ∈ Fset, (kr (img y) - G0)) - (∑ y ∈ Fset, (gr y - G0)) := by rw [h2]
    _ = _ := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro y _
      ring

section ReindexSetup

variable {dA dJ : ℤ → WithBot ℝ} {bp : ℝ} {H : ℤ → WithBot ℝ}

local notation "FF" => fOf dA dJ bp
local notation "LB" => labOf dA dJ bp
local notation "PP" => PriceSample.shiftArr FF LB

lemma filter_image_eq {S : Finset ℤ}
    (hSF : ∀ y, FF y ≠ ⊥ → y ∈ S) (hSP : ∀ ell, PP ell ≠ ⊥ → ell ∈ S)
    (hOrd : LabelOrd LB) :
    (S.filter (fun y => FF y ≠ ⊥)).image (imgF LB) =
        S.filter (fun ell => PP ell ≠ ⊥) ∧
      Set.InjOn (imgF LB) (↑(S.filter (fun y => FF y ≠ ⊥)) : Set ℤ) ∧
      (∀ y, y ∈ S.filter (fun y => FF y ≠ ⊥) ↔ FF y ≠ ⊥) ∧
      (∀ ell, ell ∈ S.filter (fun ell => PP ell ≠ ⊥) ↔ PP ell ≠ ⊥) := by
  classical
  have hFmem : ∀ y, y ∈ S.filter (fun y => FF y ≠ ⊥) ↔ FF y ≠ ⊥ := by
    intro y
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨hSF y h, h⟩⟩
  have hPmem : ∀ ell, ell ∈ S.filter (fun ell => PP ell ≠ ⊥) ↔ PP ell ≠ ⊥ := by
    intro ell
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨hSP ell h, h⟩⟩
  have himg : (S.filter (fun y => FF y ≠ ⊥)).image (imgF LB) =
      S.filter (fun ell => PP ell ≠ ⊥) := by
    apply Finset.ext
    intro ell
    constructor
    · intro hell
      rw [Finset.mem_image] at hell
      obtain ⟨y, hyF, hy_eq⟩ := hell
      have hy_ne : FF y ≠ ⊥ := (hFmem y).mp hyF
      rw [hPmem]
      rw [← hy_eq, P_img_eq_F hOrd hy_ne]
      exact hy_ne
    · intro hell
      rw [hPmem] at hell
      have hset := imgF_image_support (bp := bp) hOrd
      have hmem : ell ∈ imgF LB '' {y | FF y ≠ ⊥} := by
        rw [hset]
        exact hell
      obtain ⟨y, hy, hy_eq⟩ := hmem
      rw [Finset.mem_image]
      exact ⟨y, (hFmem y).mpr hy, hy_eq⟩
  have hinj : Set.InjOn (imgF LB) (↑(S.filter (fun y => FF y ≠ ⊥)) : Set ℤ) := by
    intro a ha b hb heq
    apply imgF_injOn hOrd
    · exact (hFmem a).mp (Finset.mem_coe.mp ha)
    · exact (hFmem b).mp (Finset.mem_coe.mp hb)
    · exact heq
  exact ⟨himg, hinj, hFmem, hPmem⟩

lemma S_sum_sub_eq_zero {S : Finset ℤ}
    (hSF : ∀ y, FF y ≠ ⊥ → y ∈ S) (hSP : ∀ ell, PP ell ≠ ⊥ → ell ∈ S)
    (hOrd : LabelOrd LB) :
    (∑ x ∈ S, (WithBot.unbotD 0 (kBotJ false x FF H LB) -
        WithBot.unbotD 0 (gSup PP H))) -
      (∑ y ∈ S, (WithBot.unbotD 0 (gvBot false y FF H LB) -
        WithBot.unbotD 0 (gSup PP H))) = 0 := by
  classical
  obtain ⟨himg, hinj, hFmem, hPmem⟩ :=
    filter_image_eq (S := S) (dA := dA) (dJ := dJ) (bp := bp) hSF hSP hOrd
  have hPsub : S.filter (fun ell => PP ell ≠ ⊥) ⊆ S := Finset.filter_subset _ _
  have hFsub : S.filter (fun y => FF y ≠ ⊥) ⊆ S := Finset.filter_subset _ _
  have hkr_out : ∀ x ∈ S, x ∉ S.filter (fun ell => PP ell ≠ ⊥) →
      WithBot.unbotD 0 (kBotJ false x FF H LB) = WithBot.unbotD 0 (gSup PP H) := by
    intro x hx hxp
    have hPx : PP x = ⊥ := by
      by_contra hne
      exact hxp ((hPmem x).mpr hne)
    rw [kBotJ_eq_gSup_of_P_bot hPx]
  have hgr_out : ∀ y ∈ S, y ∉ S.filter (fun y => FF y ≠ ⊥) →
      WithBot.unbotD 0 (gvBot false y FF H LB) = WithBot.unbotD 0 (gSup PP H) := by
    intro y hy hyf
    have hyF : FF y = ⊥ := by
      by_contra hne
      exact hyf ((hFmem y).mpr hne)
    rw [gvBot_eq_gSup_of_f_bot hyF]
  have hreindex := reindex_sum_sub
    (kr := fun ell => WithBot.unbotD 0 (kBotJ false ell FF H LB))
    (gr := fun y => WithBot.unbotD 0 (gvBot false y FF H LB))
    (G0 := WithBot.unbotD 0 (gSup PP H)) (img := imgF LB)
    (Fset := S.filter (fun y => FF y ≠ ⊥)) (Pset := S.filter (fun ell => PP ell ≠ ⊥)) (S := S)
    hPsub hFsub hkr_out hgr_out himg hinj
  rw [hreindex]
  apply Finset.sum_eq_zero
  intro y hy
  have hyF : FF y ≠ ⊥ := (hFmem y).mp hy
  have hKv : kBotJ false (imgF LB y) FF H LB = gvBot false y FF H LB := by
    simp only [kBotJ, gvBot]
    exact gSup_congr (S_pair_array hOrd hyF)
  rw [hKv, sub_self]

lemma wb_min_ne_bot {a b : WithBot ℝ} (ha : a ≠ ⊥) (hb : b ≠ ⊥) : min a b ≠ ⊥ := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]; exact ha
  · rw [min_eq_right h]; exact hb

lemma wb_add_ne_bot {a b : WithBot ℝ} (ha : a ≠ ⊥) (hb : b ≠ ⊥) : a + b ≠ ⊥ := by
  cases a with
  | bot => simp at ha
  | coe x =>
    cases b with
    | bot => simp at hb
    | coe y => rw [← WithBot.coe_add]; simp

lemma wb_max_ne_bot_left {a b : WithBot ℝ} (ha : a ≠ ⊥) : max a b ≠ ⊥ :=
  fun hb => ha ((wb_max_eq_bot_iff _ _).mp hb).1

lemma wb_lt_iff_unbotD {a b : WithBot ℝ} (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    a < b ↔ WithBot.unbotD 0 a < WithBot.unbotD 0 b := by
  cases a with
  | bot => simp at ha
  | coe x =>
    cases b with
    | bot => simp at hb
    | coe y => simp

lemma fOf_ne_bot_of_lab_false {dA dJ : ℤ → WithBot ℝ} {bp : ℝ} {y : ℤ}
    (h : labOf dA dJ bp y = some false) : fOf dA dJ bp y ≠ ⊥ := by
  intro hb
  have hnone : labOf dA dJ bp y = none := labVal_none_iff.mpr hb
  rw [h] at hnone
  simp at hnone

lemma boundary_unique {dA dJ : ℤ → WithBot ℝ} {bp : ℝ} {z y : ℤ}
    (hOrd : LabelOrd (labOf dA dJ bp)) (htz : labOf dA dJ bp z = some true)
    (hfz : labOf dA dJ bp (z + 1) = some false) (hty : labOf dA dJ bp y = some true)
    (hfy : labOf dA dJ bp (y + 1) = some false) : y = z := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (hOrd (y + 1) z (by omega) hfy) htz
  · exact (hOrd (z + 1) y (by omega) hfz) hty

/-- The two positive-part terms of `priceInt` written with `fOf` and `gvBot`. -/
def pintOf (dA dJ : ℤ → WithBot ℝ) (bp : ℝ) (H : ℤ → WithBot ℝ) (z : ℤ) : ℝ :=
  let u := WithBot.unbotD 0 (fOf dA dJ bp z)
  let w := WithBot.unbotD 0 (fOf dA dJ bp (z + 1))
  let cA := if fOf dA dJ bp (z + 1) < fOf dA dJ bp z then z + 1 else z
  let cB := if fOf dA dJ bp (z + 1) < fOf dA dJ bp z then z else z - 1
  let gA := WithBot.unbotD 0 (gvBot true z (fOf dA dJ bp) H (labOf dA dJ bp))
  let gB := WithBot.unbotD 0 (gvBot true (z + 1) (fOf dA dJ bp) H (labOf dA dJ bp))
  max (min u w + WithBot.unbotD 0 (H cA) - gA) 0 +
    max (min u w + WithBot.unbotD 0 (H cB) - gB) 0

lemma E_sum_sub_eq_pint {S : Finset ℤ} {z : ℤ}
    (hSF : ∀ y, FF y ≠ ⊥ → y ∈ S) (hSP : ∀ ell, PP ell ≠ ⊥ → ell ∈ S)
    (hFsup : {y : ℤ | FF y ≠ ⊥}.Finite)
    (hOrd : LabelOrd LB) (htz : LB z = some true) (hfz : LB (z + 1) = some false)
    (huw : FF z ≠ FF (z + 1)) (hHne : ∀ y, H y ≠ ⊥) :
    (∑ x ∈ S, (WithBot.unbotD 0 (kBotJ true x FF H LB) -
        WithBot.unbotD 0 (gSup PP H))) -
      (∑ y ∈ S, (WithBot.unbotD 0 (gvBot true y FF H LB) -
        WithBot.unbotD 0 (gSup PP H))) = pintOf dA dJ bp H z := by
  classical
  have hFz : FF z ≠ ⊥ := fOf_ne_bot_of_lab_true htz
  have hFz1 : FF (z + 1) ≠ ⊥ := fOf_ne_bot_of_lab_false hfz
  have hlz : PriceSample.launchLab z FF LB z = some true := by
    rw [launchLab_at]; exact htz
  have hlm1 : PriceSample.launchLab z FF LB (z - 1) = some true :=
    L1_at_zm1_is_true hOrd htz
  have hl2 : PriceSample.launchLab (z + 1) FF LB (z + 1) = some false :=
    L2_zp1_eq hfz
  have hB1fin : (Set.range (fun y =>
      PriceSample.shiftArr (PriceSample.launchArr z (fOf dA dJ bp))
        (PriceSample.launchLab z (fOf dA dJ bp) (labOf dA dJ bp)) y + H y)).Finite :=
    range_add_left_finite H (shiftArr_support_finite (launchArr_support_finite hFsup z) _)
  have hB2fin : (Set.range (fun y =>
      PriceSample.shiftArr (PriceSample.launchArr (z + 1) (fOf dA dJ bp))
        (PriceSample.launchLab (z + 1) (fOf dA dJ bp) (labOf dA dJ bp)) y + H y)).Finite :=
    range_add_left_finite H
      (shiftArr_support_finite (launchArr_support_finite hFsup (z + 1)) _)
  have hA1fin : (Set.range (fun y =>
      PriceSample.launchArr (z - 1) PP y + H y)).Finite :=
    kSup_range_finite (H := H) hFsup (z - 1)
  have hA2fin : (Set.range (fun y =>
      PriceSample.launchArr (z + 1) PP y + H y)).Finite :=
    kSup_range_finite (H := H) hFsup (z + 1)
  have hB1ne : gvBot true z FF H LB ≠ ⊥ := by
    apply gSup_ne_bot_of_some (y := z - 1) _ (hHne (z - 1)) hB1fin
    simp [PriceSample.shiftArr, hlm1, hlz, show z - 1 + 1 = z by omega,
      launchArr_at, hFz]
  have hB2ne : gvBot true (z + 1) FF H LB ≠ ⊥ := by
    apply gSup_ne_bot_of_some (y := z + 1) _ (hHne (z + 1)) hB2fin
    simp [PriceSample.shiftArr, hl2, launchArr_at, hFz1]
  have hK1 : kBotJ true (z - 1) FF H LB =
      max (min (FF z) (FF (z + 1)) +
          H (if FF (z + 1) < FF z then z + 1 else z)) (gvBot true z FF H LB) :=
    K1_max_identity hOrd htz hfz huw hA1fin hB1fin
  have hK2 : kBotJ true (z + 1) FF H LB =
      max (min (FF z) (FF (z + 1)) +
          H (if FF (z + 1) < FF z then z else z - 1)) (gvBot true (z + 1) FF H LB) :=
    K2_max_identity hOrd htz hfz huw hA2fin hB2fin
  obtain ⟨himg, hinj, hFmem, hPmem⟩ :=
    filter_image_eq (S := S) (dA := dA) (dJ := dJ) (bp := bp) hSF hSP hOrd
  have hPsub : S.filter (fun ell => PP ell ≠ ⊥) ⊆ S := Finset.filter_subset _ _
  have hFsub : S.filter (fun y => FF y ≠ ⊥) ⊆ S := Finset.filter_subset _ _
  have hkr_out : ∀ x ∈ S, x ∉ S.filter (fun ell => PP ell ≠ ⊥) →
      WithBot.unbotD 0 (kBotJ true x FF H LB) = WithBot.unbotD 0 (gSup PP H) := by
    intro x hx hxp
    have hPx : PP x = ⊥ := by
      by_contra hne
      exact hxp ((hPmem x).mpr hne)
    rw [kBotJ_eq_gSup_of_P_bot hPx]
  have hgr_out : ∀ y ∈ S, y ∉ S.filter (fun y => FF y ≠ ⊥) →
      WithBot.unbotD 0 (gvBot true y FF H LB) = WithBot.unbotD 0 (gSup PP H) := by
    intro y hy hyf
    have hyF : FF y = ⊥ := by
      by_contra hne
      exact hyf ((hFmem y).mpr hne)
    rw [gvBot_eq_gSup_of_f_bot hyF]
  have hreindex := reindex_sum_sub
    (kr := fun ell => WithBot.unbotD 0 (kBotJ true ell FF H LB))
    (gr := fun y => WithBot.unbotD 0 (gvBot true y FF H LB))
    (G0 := WithBot.unbotD 0 (gSup PP H)) (img := imgF LB)
    (Fset := S.filter (fun y => FF y ≠ ⊥)) (Pset := S.filter (fun ell => PP ell ≠ ⊥)) (S := S)
    hPsub hFsub hkr_out hgr_out himg hinj
  rw [hreindex]
  have hz1not : (z + 1 : ℤ) ≠ z := by omega
  have hzin : z ∈ S.filter (fun y => FF y ≠ ⊥) := (hFmem z).mpr hFz
  have hz1in : z + 1 ∈ S.filter (fun y => FF y ≠ ⊥) := (hFmem (z + 1)).mpr hFz1
  have hterm_z : WithBot.unbotD 0 (kBotJ true (imgF LB z) FF H LB) -
      WithBot.unbotD 0 (gvBot true z FF H LB) =
      max (min (WithBot.unbotD 0 (FF z)) (WithBot.unbotD 0 (FF (z + 1))) +
        WithBot.unbotD 0 (H (if FF (z + 1) < FF z then z + 1 else z)) -
        WithBot.unbotD 0 (gvBot true z FF H LB)) 0 := by
    have himgz : imgF LB z = z - 1 := by simp [imgF, htz]
    rw [himgz, hK1]
    have hL : min (FF z) (FF (z + 1)) +
        H (if FF (z + 1) < FF z then z + 1 else z) ≠ ⊥ :=
      wb_add_ne_bot (wb_min_ne_bot hFz hFz1) (hHne _)
    rw [unbotD_max_of_ne hL hB1ne,
      unbotD_add_of_ne (wb_min_ne_bot hFz hFz1) (hHne _),
      unbotD_min_of_ne hFz hFz1, wb_max_sub_right]
  have hterm_z1 : WithBot.unbotD 0 (kBotJ true (imgF LB (z + 1)) FF H LB) -
      WithBot.unbotD 0 (gvBot true (z + 1) FF H LB) =
      max (min (WithBot.unbotD 0 (FF z)) (WithBot.unbotD 0 (FF (z + 1))) +
        WithBot.unbotD 0 (H (if FF (z + 1) < FF z then z else z - 1)) -
        WithBot.unbotD 0 (gvBot true (z + 1) FF H LB)) 0 := by
    have himgz1 : imgF LB (z + 1) = z + 1 := by simp [imgF, hfz]
    rw [himgz1, hK2]
    have hL : min (FF z) (FF (z + 1)) +
        H (if FF (z + 1) < FF z then z else z - 1) ≠ ⊥ :=
      wb_add_ne_bot (wb_min_ne_bot hFz hFz1) (hHne _)
    rw [unbotD_max_of_ne hL hB2ne,
      unbotD_add_of_ne (wb_min_ne_bot hFz hFz1) (hHne _),
      unbotD_min_of_ne hFz hFz1, wb_max_sub_right]
  have hsum_eq : (∑ y ∈ S.filter (fun y => FF y ≠ ⊥),
      (WithBot.unbotD 0 (kBotJ true (imgF LB y) FF H LB) -
        WithBot.unbotD 0 (gvBot true y FF H LB))) =
      (max (min (WithBot.unbotD 0 (FF z)) (WithBot.unbotD 0 (FF (z + 1))) +
        WithBot.unbotD 0 (H (if FF (z + 1) < FF z then z + 1 else z)) -
        WithBot.unbotD 0 (gvBot true z FF H LB)) 0) +
      (max (min (WithBot.unbotD 0 (FF z)) (WithBot.unbotD 0 (FF (z + 1))) +
        WithBot.unbotD 0 (H (if FF (z + 1) < FF z then z else z - 1)) -
        WithBot.unbotD 0 (gvBot true (z + 1) FF H LB)) 0) := by
    calc
      _ = ∑ y ∈ S.filter (fun y => FF y ≠ ⊥),
          ((if y = z then max (min (WithBot.unbotD 0 (FF z)) (WithBot.unbotD 0 (FF (z + 1))) +
              WithBot.unbotD 0 (H (if FF (z + 1) < FF z then z + 1 else z)) -
              WithBot.unbotD 0 (gvBot true z FF H LB)) 0 else 0) +
            (if y = z + 1 then max (min (WithBot.unbotD 0 (FF z)) (WithBot.unbotD 0 (FF (z + 1))) +
              WithBot.unbotD 0 (H (if FF (z + 1) < FF z then z else z - 1)) -
              WithBot.unbotD 0 (gvBot true (z + 1) FF H LB)) 0 else 0)) := by
        apply Finset.sum_congr rfl
        intro y hy
        have hyF : FF y ≠ ⊥ := (hFmem y).mp hy
        by_cases hyz : y = z
        · subst y
          simp [hz1not.symm, hterm_z]
        · by_cases hyz1 : y = z + 1
          · subst y
            simp [hz1not, hterm_z1]
          · have hKv : kBotJ true (imgF LB y) FF H LB = gvBot true y FF H LB := by
              by_cases hty : LB y = some true
              · have hno : LB (y + 1) ≠ some false := by
                  intro hfy
                  exact hyz (boundary_unique hOrd htz hfz hty hfy)
                have himgy : imgF LB y = y - 1 := by simp [imgF, hty]
                rw [himgy]
                simp only [kBotJ, gvBot]
                exact gSup_congr (E_pair_out_true hOrd hty hno hyF)
              · have hyLab : LB y = some false := (labOf_cases_of_fOf_ne hyF).resolve_left hty
                have hno : LB (y - 1) ≠ some true := by
                  intro ht1
                  have hf_at : LB ((y - 1) + 1) = some false := by
                    rw [show (y - 1) + 1 = y by omega]
                    exact hyLab
                  have hcon := boundary_unique (z := y - 1) (y := z) hOrd ht1 hf_at htz hfz
                  have : y = z + 1 := by omega
                  exact hyz1 this
                have himgy : imgF LB y = y := by simp [imgF, hty]
                rw [himgy]
                simp only [kBotJ, gvBot]
                exact gSup_congr (E_pair_out_false hOrd hyLab hno hyF)
            rw [hKv, sub_self]
            simp [hyz, hyz1]
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp [hzin, hz1in]
  exact hsum_eq

lemma pintOf_eq_priceInt {n : Counts} {b : Bits} {r hor : Time} {l : Ordered.Offers} {o : Cut}
    (hz : fOf (PriceSample.dA n b r hor l) (PriceSample.dJ n b r hor l) bp o.2 ≠ ⊥)
    (hz1 : fOf (PriceSample.dA n b r hor l) (PriceSample.dJ n b r hor l) bp (o.2 + 1) ≠ ⊥) :
    pintOf (PriceSample.dA n b r hor l) (PriceSample.dJ n b r hor l) bp
        (PriceSample.hMax n b r) o.2 =
      PriceSample.priceInt n b r hor l o bp := by
  have hf : fOf (PriceSample.dA n b r hor l) (PriceSample.dJ n b r hor l) bp =
      PriceSample.fArr n b r hor l bp := rfl
  have hl : labOf (PriceSample.dA n b r hor l) (PriceSample.dJ n b r hor l) bp =
      PriceSample.labAt n b r hor l bp := rfl
  have hiff : (WithBot.unbotD 0 (fOf (PriceSample.dA n b r hor l)
      (PriceSample.dJ n b r hor l) bp (o.2 + 1)) <
      WithBot.unbotD 0 (fOf (PriceSample.dA n b r hor l) (PriceSample.dJ n b r hor l) bp o.2)) ↔
      (fOf (PriceSample.dA n b r hor l) (PriceSample.dJ n b r hor l) bp (o.2 + 1) <
        fOf (PriceSample.dA n b r hor l) (PriceSample.dJ n b r hor l) bp o.2) :=
    (wb_lt_iff_unbotD hz1 hz).symm
  simp only [pintOf, gvBot, gSup, PriceSample.priceInt, PriceSample.czVal,
    PriceSample.cz1Val, PriceSample.uVal, PriceSample.wVal, PriceSample.gVal, gt_iff_lt,
    ← hf, ← hl, reduceIte, hiff]

end ReindexSetup

end TetrominoDeposition.Exchange.PriceIdentity
