/-
Le Chen. Pure WithBot array identities for translation shiftArr and launch updates:
pair-image bijection, S commutation, and boundary K max formulas (Pillar 1 pieces).
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.BelowStep
public import TetrominoDeposition.Exchange.PriceIdentity.RingStep

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable



def LabelOrd (lab : ℤ → Option Bool) : Prop :=
  ∀ x₁ x₂ : ℤ, x₁ ≤ x₂ → lab x₁ = some false → lab x₂ ≠ some true

def fOf (dA dJ : ℤ → WithBot ℝ) (bp : ℝ) (y : ℤ) : WithBot ℝ :=
  max (dA y) (dJ y + (bp : WithBot ℝ))

def labOf (dA dJ : ℤ → WithBot ℝ) (bp : ℝ) (y : ℤ) : Option Bool :=
  labVal (dA y) (dJ y) bp

lemma fOf_eq_bot_of_lab_none {dA dJ : ℤ → WithBot ℝ} {bp : ℝ} {y : ℤ}
    (h : labOf dA dJ bp y = none) : fOf dA dJ bp y = ⊥ :=
  (labVal_none_iff).mp h

lemma fOf_ne_bot_of_lab_true {dA dJ : ℤ → WithBot ℝ} {bp : ℝ} {y : ℤ}
    (h : labOf dA dJ bp y = some true) : fOf dA dJ bp y ≠ ⊥ :=
  labVal_ne_bot_left (by rw [show labVal (dA y) (dJ y) bp = some true from h]; simp)

lemma labOf_cases_of_fOf_ne {dA dJ : ℤ → WithBot ℝ} {bp : ℝ} {y : ℤ}
    (h : fOf dA dJ bp y ≠ ⊥) :
    labOf dA dJ bp y = some true ∨ labOf dA dJ bp y = some false := by
  have hne : labOf dA dJ bp y ≠ none := fun hn => h (fOf_eq_bot_of_lab_none hn)
  cases hl : labOf dA dJ bp y with
  | none => exact absurd hl hne
  | some b => cases b with
    | true => exact Or.inl rfl
    | false => exact Or.inr rfl

lemma lab_ne_true_of_not_true {lab : ℤ → Option Bool} {y : ℤ}
    (h1 : lab y ≠ some true) (h2 : lab y ≠ some false) : lab y = none := by
  cases h : lab y with
  | none => rfl
  | some b => cases b with
    | true => exact absurd h h1
    | false => exact absurd h h2

lemma labOf_true_of_dJlt {dA dJ : ℤ → WithBot ℝ} {bp : ℝ} {y : ℤ}
    (hlt : dJ y + (bp : WithBot ℝ) < dA y) :
    labOf dA dJ bp y = some true ∧ fOf dA dJ bp y ≠ ⊥ := by
  have hne : fOf dA dJ bp y ≠ ⊥ := by
    intro hb
    have hmax : max (dA y) (dJ y + (bp : WithBot ℝ)) = ⊥ := hb
    have h1 := (wb_max_eq_bot_iff _ _).mp hmax |>.1
    simp [h1] at hlt
  refine ⟨?_, hne⟩
  unfold labOf labVal
  have hne' : max (dA y) (dJ y + (bp : WithBot ℝ)) ≠ ⊥ := hne
  rw [ite_eq_right hne', ite_eq_right (not_lt_of_ge hlt.le)]

lemma labOf_false_of_dAlt {dA dJ : ℤ → WithBot ℝ} {bp : ℝ} {y : ℤ}
    (hlt : dA y < dJ y + (bp : WithBot ℝ)) :
    labOf dA dJ bp y = some false ∧ fOf dA dJ bp y ≠ ⊥ := by
  have hne : fOf dA dJ bp y ≠ ⊥ := by
    intro hb
    have hmax : max (dA y) (dJ y + (bp : WithBot ℝ)) = ⊥ := hb
    have h2 := (wb_max_eq_bot_iff _ _).mp hmax |>.2
    simp [h2] at hlt
  refine ⟨?_, hne⟩
  unfold labOf labVal
  have hne' : max (dA y) (dJ y + (bp : WithBot ℝ)) ≠ ⊥ := hne
  rw [ite_eq_right hne', ite_eq_left hlt]

def imgF (lab : ℤ → Option Bool) (y : ℤ) : ℤ :=
  if lab y = some true then y - 1 else y

lemma shiftArr_slots {F : ℤ → WithBot ℝ} {lab : ℤ → Option Bool} {x : ℤ} :
    PriceSample.shiftArr F lab x =
      max (if lab x = some true then ⊥ else F x)
          (if lab (x + 1) = some true then F (x + 1) else ⊥) := rfl

lemma P_eq_F_of_true {dA dJ : ℤ → WithBot ℝ} {bp : ℝ} {y : ℤ}
    (hOrd : LabelOrd (labOf dA dJ bp)) (hy : labOf dA dJ bp y = some true) :
    PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp) (y - 1) = fOf dA dJ bp y := by
  have hne : labOf dA dJ bp (y - 1) ≠ some false := by
    intro hf
    exact hOrd (y - 1) y (by omega) hf hy
  rw [shiftArr_slots]
  have hx1 : y - 1 + 1 = y := by ring
  rw [hx1, ite_eq_left hy]
  by_cases h1 : labOf dA dJ bp (y - 1) = some true
  · rw [ite_eq_left h1]; simp
  · rw [ite_eq_right h1, fOf_eq_bot_of_lab_none (lab_ne_true_of_not_true h1 hne)]
    simp

lemma P_eq_F_of_false {dA dJ : ℤ → WithBot ℝ} {bp : ℝ} {y : ℤ}
    (hOrd : LabelOrd (labOf dA dJ bp)) (hy : labOf dA dJ bp y = some false) :
    PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp) y = fOf dA dJ bp y := by
  have hnt : labOf dA dJ bp (y + 1) ≠ some true := by
    intro ht
    exact hOrd y (y + 1) (by omega) hy ht
  have h1 : labOf dA dJ bp y ≠ some true := by rw [hy]; simp
  rw [shiftArr_slots, ite_eq_right h1, ite_eq_right hnt]
  simp

lemma P_img_eq_F {dA dJ : ℤ → WithBot ℝ} {bp : ℝ} {y : ℤ}
    (hOrd : LabelOrd (labOf dA dJ bp)) (hy : fOf dA dJ bp y ≠ ⊥) :
    PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp) (imgF (labOf dA dJ bp) y) =
      fOf dA dJ bp y := by
  rcases labOf_cases_of_fOf_ne hy with ht | hf
  · unfold imgF
    rw [ite_eq_left ht]
    exact P_eq_F_of_true hOrd ht
  · unfold imgF
    rw [ite_eq_right (by rw [hf]; simp : labOf dA dJ bp y ≠ some true)]
    exact P_eq_F_of_false hOrd hf

lemma imgF_injOn {dA dJ : ℤ → WithBot ℝ} {bp : ℝ}
    (hOrd : LabelOrd (labOf dA dJ bp)) :
    Set.InjOn (imgF (labOf dA dJ bp)) {y | fOf dA dJ bp y ≠ ⊥} := by
  intro y₁ hy₁ y₂ hy₂ heq
  change fOf dA dJ bp y₁ ≠ ⊥ at hy₁
  change fOf dA dJ bp y₂ ≠ ⊥ at hy₂
  unfold imgF at heq
  by_cases h1 : labOf dA dJ bp y₁ = some true <;>
    by_cases h2 : labOf dA dJ bp y₂ = some true
  · rw [ite_eq_left h1, ite_eq_left h2] at heq; omega
  · rw [ite_eq_left h1, ite_eq_right h2] at heq
    rcases labOf_cases_of_fOf_ne hy₂ with h | h
    · exact absurd h h2
    · exact absurd h1 (hOrd y₂ y₁ (by omega) h)
  · rw [ite_eq_right h1, ite_eq_left h2] at heq
    rcases labOf_cases_of_fOf_ne hy₁ with h | h
    · exact absurd h h1
    · exact absurd h2 (hOrd y₁ y₂ (by omega) h)
  · rw [ite_eq_right h1, ite_eq_right h2] at heq
    exact heq

lemma imgF_image_support {dA dJ : ℤ → WithBot ℝ} {bp : ℝ}
    (hOrd : LabelOrd (labOf dA dJ bp)) :
    imgF (labOf dA dJ bp) '' {y | fOf dA dJ bp y ≠ ⊥} =
      {ell | PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp) ell ≠ ⊥} := by
  ext ell
  constructor
  · rintro ⟨y, hy, rfl⟩
    change fOf dA dJ bp y ≠ ⊥ at hy
    change PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp) (imgF (labOf dA dJ bp) y) ≠ ⊥
    rw [P_img_eq_F hOrd hy]
    exact hy
  · intro hP
    change PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp) ell ≠ ⊥ at hP
    by_cases h2 : labOf dA dJ bp (ell + 1) = some true
    · have hF2 : fOf dA dJ bp (ell + 1) ≠ ⊥ := fOf_ne_bot_of_lab_true h2
      refine ⟨ell + 1, hF2, ?_⟩
      simp [imgF, h2]
    · have h1 : labOf dA dJ bp ell ≠ some true := by
        intro h1
        apply hP
        rw [shiftArr_slots]
        simp [h1, h2]
      have hF1 : fOf dA dJ bp ell ≠ ⊥ := by
        intro hb
        apply hP
        rw [shiftArr_slots]
        simp [h1, h2, hb]
      refine ⟨ell, hF1, ?_⟩
      simp [imgF, h1]


lemma launchLab_at (a : ℤ) (F : ℤ → WithBot ℝ) (lab : ℤ → Option Bool) :
    PriceSample.launchLab a F lab a = lab a := by
  unfold PriceSample.launchLab
  have h : ¬ (a = a - 1 ∨ a = a + 1) := by omega
  rw [ite_eq_right h]

lemma launchLab_left (a : ℤ) (F : ℤ → WithBot ℝ) (lab : ℤ → Option Bool) :
    PriceSample.launchLab a F lab (a - 1) =
      if F (a - 1) < F a then lab a else lab (a - 1) := by
  unfold PriceSample.launchLab
  have h : (a - 1 = a - 1 ∨ a - 1 = a + 1) := Or.inl rfl
  rw [ite_eq_left h]

lemma launchLab_right (a : ℤ) (F : ℤ → WithBot ℝ) (lab : ℤ → Option Bool) :
    PriceSample.launchLab a F lab (a + 1) =
      if F (a + 1) < F a then lab a else lab (a + 1) := by
  unfold PriceSample.launchLab
  have h1 : a + 1 ≠ a - 1 := by omega
  have h : (a + 1 = a - 1 ∨ a + 1 = a + 1) := Or.inr rfl
  rw [ite_eq_left h]

lemma launchLab_far {a y : ℤ} (F : ℤ → WithBot ℝ) (lab : ℤ → Option Bool)
    (h1 : y ≠ a - 1) (h2 : y ≠ a + 1) :
    PriceSample.launchLab a F lab y = lab y := by
  unfold PriceSample.launchLab
  rw [ite_eq_right (by tauto)]

lemma P_left_of_succ_true {dA dJ : ℤ → WithBot ℝ} {bp : ℝ} {x : ℤ}
    (hOrd : LabelOrd (labOf dA dJ bp)) (hs : labOf dA dJ bp (x + 1) = some true) :
    PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp) x = fOf dA dJ bp (x + 1) := by
  have hnf : labOf dA dJ bp x ≠ some false := by
    intro hf
    exact hOrd x (x + 1) (by omega) hf hs
  rw [shiftArr_slots, ite_eq_left hs]
  by_cases h1 : labOf dA dJ bp x = some true
  · rw [ite_eq_left h1]
    simp
  · rw [ite_eq_right h1]
    rw [fOf_eq_bot_of_lab_none (lab_ne_true_of_not_true h1 hnf)]
    simp

lemma P_eq_bot_boundary {dA dJ : ℤ → WithBot ℝ} {bp : ℝ} {z : ℤ}
    (ht : labOf dA dJ bp z = some true) (hf : labOf dA dJ bp (z + 1) = some false) :
    PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp) z = ⊥ := by
  rw [shiftArr_slots, ite_eq_left ht]
  have hnt : labOf dA dJ bp (z + 1) ≠ some true := by rw [hf]; simp
  rw [ite_eq_right hnt]
  simp

section BoundaryVals

variable {dA dJ : ℤ → WithBot ℝ} {bp : ℝ} {z : ℤ}

lemma A1_at_z (ht : labOf dA dJ bp z = some true) (hf : labOf dA dJ bp (z + 1) = some false)
    (hOrd : LabelOrd (labOf dA dJ bp)) :
    PriceSample.launchArr (z - 1) (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp)) z =
      fOf dA dJ bp z := by
  have h1 : z ≠ z - 1 := by omega
  have h2 : z = z - 1 + 1 := by ring
  have hne : PriceSample.launchArr (z - 1)
      (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp)) z =
      max (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp) z)
          (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp) (z - 1)) :=
    launchArr_ne_of_ne h1 (Or.inr (by omega)) _
  rw [hne, P_eq_bot_boundary ht hf, P_eq_F_of_true hOrd ht]
  simp

lemma A1_at_zp1 (hf : labOf dA dJ bp (z + 1) = some false)
    (hOrd : LabelOrd (labOf dA dJ bp)) :
    PriceSample.launchArr (z - 1) (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp)) (z + 1) =
      fOf dA dJ bp (z + 1) := by
  have h1 : z + 1 ≠ z - 1 := by omega
  have h2 : z + 1 ≠ (z - 1) - 1 := by omega
  have h3 : z + 1 ≠ (z - 1) + 1 := by omega
  rw [launchArr_far h1 h2 h3, P_eq_F_of_false hOrd hf]

lemma A2_at_zm1 (ht : labOf dA dJ bp z = some true) (hOrd : LabelOrd (labOf dA dJ bp)) :
    PriceSample.launchArr (z + 1) (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp)) (z - 1) =
      fOf dA dJ bp z := by
  have h1 : z - 1 ≠ z + 1 := by omega
  have h2 : z - 1 ≠ (z + 1) - 1 := by omega
  have h3 : z - 1 ≠ (z + 1) + 1 := by omega
  rw [launchArr_far h1 h2 h3]
  exact P_eq_F_of_true hOrd ht

lemma A2_at_z (ht : labOf dA dJ bp z = some true) (hf : labOf dA dJ bp (z + 1) = some false)
    (hOrd : LabelOrd (labOf dA dJ bp)) :
    PriceSample.launchArr (z + 1) (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp)) z =
      fOf dA dJ bp (z + 1) := by
  have h1 : z ≠ z + 1 := by omega
  have h2 : z = (z + 1) - 1 := by ring
  have hne : PriceSample.launchArr (z + 1)
      (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp)) z =
      max (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp) z)
          (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp) ((z + 1))) :=
    launchArr_ne_of_ne h1 (Or.inl (by omega)) _
  rw [hne, P_eq_bot_boundary ht hf, P_eq_F_of_false hOrd hf]
  simp

end BoundaryVals


lemma lab_not_true_right {lab : ℤ → Option Bool} (hOrd : LabelOrd lab) {y : ℤ}
    (hy : lab y = some false) : lab (y + 1) ≠ some true := by
  intro ht
  exact hOrd y (y + 1) (by omega) hy ht

section PairBounds

variable {dA dJ : ℤ → WithBot ℝ} {bp : ℝ} {z : ℤ}

-- Abbreviations via local definitions expanded with `simp only`:
noncomputable def G1 (dA dJ : ℤ → WithBot ℝ) (bp : ℝ) (z : ℤ) := PriceSample.launchArr z (fOf dA dJ bp)
noncomputable def L1 (dA dJ : ℤ → WithBot ℝ) (bp : ℝ) (z : ℤ) := PriceSample.launchLab z (fOf dA dJ bp) (labOf dA dJ bp)

lemma L1_z (ht : labOf dA dJ bp z = some true) :
    L1 dA dJ bp z z = some true := by
  unfold L1
  rw [launchLab_at, ht]

lemma L1_zp1 (ht : labOf dA dJ bp z = some true) (hf : labOf dA dJ bp (z + 1) = some false) :
    L1 dA dJ bp z (z + 1) =
      if fOf dA dJ bp (z + 1) < fOf dA dJ bp z then some true else some false := by
  unfold L1
  rw [launchLab_right, ht, hf]

lemma L1_zp2_ne (hOrd : LabelOrd (labOf dA dJ bp)) (hf : labOf dA dJ bp (z + 1) = some false) :
    L1 dA dJ bp z (z + 2) ≠ some true := by
  unfold L1
  rw [launchLab_far _ _ (by omega : z + 2 ≠ z - 1) (by omega : z + 2 ≠ z + 1)]
  have hnt := lab_not_true_right hOrd hf
  have he : z + 1 + 1 = z + 2 := by ring
  rw [← he]
  exact hnt

lemma G1_z : PriceSample.launchArr z (fOf dA dJ bp) z = fOf dA dJ bp z + 1 := launchArr_at _ _

lemma G1_zm1 : PriceSample.launchArr z (fOf dA dJ bp) (z - 1) =
    max (fOf dA dJ bp (z - 1)) (fOf dA dJ bp z) := launchArr_left _ _

lemma G1_zp1 : PriceSample.launchArr z (fOf dA dJ bp) (z + 1) =
    max (fOf dA dJ bp (z + 1)) (fOf dA dJ bp z) := launchArr_right _ _

-- B1 value at a point via shiftArr_slots with G1/L1:
lemma B1_unfold (x : ℤ) :
    PriceSample.shiftArr (PriceSample.launchArr z (fOf dA dJ bp))
      (PriceSample.launchLab z (fOf dA dJ bp) (labOf dA dJ bp)) x =
      max (if L1 dA dJ bp z x = some true then ⊥ else PriceSample.launchArr z (fOf dA dJ bp) x)
          (if L1 dA dJ bp z (x + 1) = some true then PriceSample.launchArr z (fOf dA dJ bp) (x + 1) else ⊥) := by
  rw [shiftArr_slots]
  rfl



lemma B1_le_at_z (ht : labOf dA dJ bp z = some true) (hf : labOf dA dJ bp (z + 1) = some false) :
    PriceSample.shiftArr (PriceSample.launchArr z (fOf dA dJ bp))
      (PriceSample.launchLab z (fOf dA dJ bp) (labOf dA dJ bp)) z ≤ fOf dA dJ bp z := by
  rw [B1_unfold]
  apply max_le
  · simp [L1_z ht]
  · by_cases hlt : fOf dA dJ bp (z + 1) < fOf dA dJ bp z
    · have hL : L1 dA dJ bp z (z + 1) = some true := by
        rw [L1_zp1 ht hf]; simp [hlt]
      rw [ite_eq_left hL, G1_zp1]
      exact max_le (le_of_lt hlt) le_rfl
    · have hL : L1 dA dJ bp z (z + 1) ≠ some true := by
        rw [L1_zp1 ht hf]; simp [hlt]
      rw [ite_eq_right hL]
      exact bot_le

lemma B1_ge_at_z (ht : labOf dA dJ bp z = some true) (hf : labOf dA dJ bp (z + 1) = some false)
    (hgt : fOf dA dJ bp (z + 1) < fOf dA dJ bp z) :
    fOf dA dJ bp z ≤ PriceSample.shiftArr (PriceSample.launchArr z (fOf dA dJ bp))
      (PriceSample.launchLab z (fOf dA dJ bp) (labOf dA dJ bp)) z := by
  rw [B1_unfold]
  have hL : L1 dA dJ bp z (z + 1) = some true := by
    rw [L1_zp1 ht hf]; simp [hgt]
  have hslot2 : (if L1 dA dJ bp z (z + 1) = some true then
      PriceSample.launchArr z (fOf dA dJ bp) (z + 1) else ⊥) =
      PriceSample.launchArr z (fOf dA dJ bp) (z + 1) := by
    rw [ite_eq_left hL]
  rw [hslot2, G1_zp1]
  exact le_trans (le_max_right _ _) (le_max_right _ _)


lemma B1_le_at_zp1 (hOrd : LabelOrd (labOf dA dJ bp)) (ht : labOf dA dJ bp z = some true)
    (hf : labOf dA dJ bp (z + 1) = some false) :
    PriceSample.shiftArr (PriceSample.launchArr z (fOf dA dJ bp))
      (PriceSample.launchLab z (fOf dA dJ bp) (labOf dA dJ bp)) (z + 1) ≤ fOf dA dJ bp (z + 1) := by
  rw [B1_unfold]
  have hxs : z + 1 + 1 = z + 2 := by ring
  rw [hxs]
  apply max_le
  · by_cases hlt : fOf dA dJ bp (z + 1) < fOf dA dJ bp z
    · have hL : L1 dA dJ bp z (z + 1) = some true := by
        rw [L1_zp1 ht hf]; simp [hlt]
      rw [ite_eq_left hL]
      exact bot_le
    · have hL : L1 dA dJ bp z (z + 1) ≠ some true := by
        rw [L1_zp1 ht hf]; simp [hlt]
      rw [ite_eq_right hL, G1_zp1]
      exact max_le le_rfl (le_of_not_gt hlt)
  · have hL2 := L1_zp2_ne hOrd hf
    rw [ite_eq_right hL2]
    exact bot_le

lemma B1_ge_at_zp1 (ht : labOf dA dJ bp z = some true) (hf : labOf dA dJ bp (z + 1) = some false)
    (hlt : fOf dA dJ bp z < fOf dA dJ bp (z + 1)) :
    fOf dA dJ bp (z + 1) ≤ PriceSample.shiftArr (PriceSample.launchArr z (fOf dA dJ bp))
      (PriceSample.launchLab z (fOf dA dJ bp) (labOf dA dJ bp)) (z + 1) := by
  rw [B1_unfold]
  have hL : L1 dA dJ bp z (z + 1) ≠ some true := by
    rw [L1_zp1 ht hf]
    have hnot : ¬ fOf dA dJ bp (z + 1) < fOf dA dJ bp z := not_lt_of_ge hlt.le
    simp [hnot, hf]
  have hslot1 : (if L1 dA dJ bp z (z + 1) = some true then
      (⊥ : WithBot ℝ) else PriceSample.launchArr z (fOf dA dJ bp) (z + 1)) =
      PriceSample.launchArr z (fOf dA dJ bp) (z + 1) := by
    rw [ite_eq_right hL]
  rw [hslot1, G1_zp1]
  exact le_trans (le_max_left _ _) (le_max_left _ _)

noncomputable def G2 (dA dJ : ℤ → WithBot ℝ) (bp : ℝ) (z : ℤ) := PriceSample.launchArr (z + 1) (fOf dA dJ bp)
noncomputable def L2 (dA dJ : ℤ → WithBot ℝ) (bp : ℝ) (z : ℤ) := PriceSample.launchLab (z + 1) (fOf dA dJ bp) (labOf dA dJ bp)

lemma B2_unfold (x : ℤ) :
    PriceSample.shiftArr (PriceSample.launchArr (z + 1) (fOf dA dJ bp))
      (PriceSample.launchLab (z + 1) (fOf dA dJ bp) (labOf dA dJ bp)) x =
      max (if L2 dA dJ bp z x = some true then ⊥ else G2 dA dJ bp z x)
          (if L2 dA dJ bp z (x + 1) = some true then G2 dA dJ bp z (x + 1) else ⊥) := by
  rw [shiftArr_slots]
  rfl


lemma L2_z_eq (ht : labOf dA dJ bp z = some true) (hf : labOf dA dJ bp (z + 1) = some false) :
    L2 dA dJ bp z z =
      if fOf dA dJ bp z < fOf dA dJ bp (z + 1) then some false else some true := by
  unfold L2 PriceSample.launchLab
  have he : (z + 1) - 1 = z := by ring
  have hmem : (z = (z + 1) - 1 ∨ z = (z + 1) + 1) := Or.inl he.symm
  rw [ite_eq_left hmem, ht, hf]


lemma L2_zp1_eq (hf : labOf dA dJ bp (z + 1) = some false) : L2 dA dJ bp z (z + 1) = some false := by
  unfold L2
  rw [launchLab_at, hf]

lemma G2_z_eq : G2 dA dJ bp z z = max (fOf dA dJ bp z) (fOf dA dJ bp (z + 1)) := by
  unfold G2
  exact launchArr_ne_of_ne (by omega : z ≠ z + 1) (Or.inl (by omega)) _

lemma G2_zm1_eq : G2 dA dJ bp z (z - 1) = fOf dA dJ bp (z - 1) := by
  unfold G2
  exact launchArr_far (by omega) (by omega) (by omega) _

lemma B2_le_at_zm1 (hOrd : LabelOrd (labOf dA dJ bp)) (ht : labOf dA dJ bp z = some true)
    (hf : labOf dA dJ bp (z + 1) = some false) :
    PriceSample.shiftArr (PriceSample.launchArr (z + 1) (fOf dA dJ bp))
      (PriceSample.launchLab (z + 1) (fOf dA dJ bp) (labOf dA dJ bp)) (z - 1) ≤ fOf dA dJ bp z := by
  rw [B2_unfold]
  have hxs : z - 1 + 1 = z := by ring
  rw [hxs]
  apply max_le
  · have hL1 : L2 dA dJ bp z (z - 1) = labOf dA dJ bp (z - 1) := by
      unfold L2
      exact launchLab_far _ _ (by omega) (by omega)
    rw [hL1]
    by_cases h1 : labOf dA dJ bp (z - 1) = some true
    · rw [ite_eq_left h1]
      exact bot_le
    · rw [ite_eq_right h1]
      have hnf : labOf dA dJ bp (z - 1) ≠ some false := by
        intro hf'
        exact hOrd (z - 1) z (by omega) hf' ht
      have hfb : fOf dA dJ bp (z - 1) = ⊥ :=
        fOf_eq_bot_of_lab_none (lab_ne_true_of_not_true h1 hnf)
      rw [G2_zm1_eq, hfb]
      simp
  · by_cases hlt : fOf dA dJ bp z < fOf dA dJ bp (z + 1)
    · have hL : L2 dA dJ bp z z = some false := by rw [L2_z_eq ht hf, ite_eq_left hlt]
      rw [ite_eq_right (by rw [hL]; simp : L2 dA dJ bp z z ≠ some true)]
      exact bot_le
    · have hL : L2 dA dJ bp z z = some true := by rw [L2_z_eq ht hf, ite_eq_right hlt]
      rw [ite_eq_left hL, G2_z_eq]
      exact max_le le_rfl (le_of_not_gt hlt)

lemma B2_ge_at_zm1 (ht : labOf dA dJ bp z = some true) (hf : labOf dA dJ bp (z + 1) = some false)
    (hgt : fOf dA dJ bp (z + 1) < fOf dA dJ bp z) :
    fOf dA dJ bp z ≤ PriceSample.shiftArr (PriceSample.launchArr (z + 1) (fOf dA dJ bp))
      (PriceSample.launchLab (z + 1) (fOf dA dJ bp) (labOf dA dJ bp)) (z - 1) := by
  rw [B2_unfold]
  have hxs : z - 1 + 1 = z := by ring
  have hL : L2 dA dJ bp z z = some true := by
    rw [L2_z_eq ht hf]
    have hn : ¬ fOf dA dJ bp z < fOf dA dJ bp (z + 1) := not_lt_of_ge hgt.le
    simp [hn]
  rw [hxs, ite_eq_left hL, G2_z_eq]
  exact le_trans (le_max_left _ _) (le_max_right _ _)

lemma B2_le_at_z (ht : labOf dA dJ bp z = some true) (hf : labOf dA dJ bp (z + 1) = some false) :
    PriceSample.shiftArr (PriceSample.launchArr (z + 1) (fOf dA dJ bp))
      (PriceSample.launchLab (z + 1) (fOf dA dJ bp) (labOf dA dJ bp)) z ≤ fOf dA dJ bp (z + 1) := by
  rw [B2_unfold]
  apply max_le
  · by_cases hlt : fOf dA dJ bp z < fOf dA dJ bp (z + 1)
    · have hL : L2 dA dJ bp z z = some false := by rw [L2_z_eq ht hf, ite_eq_left hlt]
      rw [ite_eq_right (by rw [hL]; simp : L2 dA dJ bp z z ≠ some true), G2_z_eq]
      exact max_le (le_of_lt hlt) le_rfl
    · have hL : L2 dA dJ bp z z = some true := by rw [L2_z_eq ht hf, ite_eq_right hlt]
      rw [ite_eq_left hL]
      exact bot_le
  · rw [L2_zp1_eq hf, ite_eq_right (by simp : (some false : Option Bool) ≠ some true)]
    exact bot_le

lemma B2_ge_at_z (ht : labOf dA dJ bp z = some true) (hf : labOf dA dJ bp (z + 1) = some false)
    (hlt : fOf dA dJ bp z < fOf dA dJ bp (z + 1)) :
    fOf dA dJ bp (z + 1) ≤ PriceSample.shiftArr (PriceSample.launchArr (z + 1) (fOf dA dJ bp))
      (PriceSample.launchLab (z + 1) (fOf dA dJ bp) (labOf dA dJ bp)) z := by
  rw [B2_unfold]
  have hL : L2 dA dJ bp z z = some false := by rw [L2_z_eq ht hf, ite_eq_left hlt]
  have hslot1 : (if L2 dA dJ bp z z = some true then
      (⊥ : WithBot ℝ) else G2 dA dJ bp z z) = G2 dA dJ bp z z := by
    rw [ite_eq_right (by rw [hL]; simp)]
  rw [hslot1, G2_z_eq]
  exact le_trans (le_max_right _ _) (le_max_left _ _)

end PairBounds


lemma lab_not_false_left {lab : ℤ → Option Bool} (hOrd : LabelOrd lab) {y : ℤ}
    (hy : lab y = some true) : lab (y - 1) ≠ some false := by
  intro hf
  exact hOrd (y - 1) y (by omega) hf hy

lemma launchArr_self_of_bot {P : ℤ → WithBot ℝ} {a : ℤ} (hP : P a = ⊥) :
    PriceSample.launchArr a P = P := by
  funext y
  by_cases h1 : y = a
  · subst y
    simp [PriceSample.launchArr, hP]
  · by_cases h2 : y = a - 1 ∨ y = a + 1
    · simp [PriceSample.launchArr, h1, h2, hP]
    · simp [PriceSample.launchArr, h1, h2]

lemma stayUp_self_of_bot {P : ℤ → WithBot ℝ} {a : ℤ} (hP : P a = ⊥) :
    stayUp a P = P := by
  funext y
  by_cases hy : y = a <;> simp [stayUp, hy, hP]

lemma launchLab_self_of_bot {F : ℤ → WithBot ℝ} {lab : ℤ → Option Bool} {a : ℤ}
    (hF : F a = ⊥) : PriceSample.launchLab a F lab = lab := by
  funext y
  unfold PriceSample.launchLab
  by_cases hy : y = a - 1 ∨ y = a + 1
  · rw [ite_eq_left hy, hF]
    have hnlt : ¬ F y < (⊥ : WithBot ℝ) := by simp
    rw [ite_eq_right hnlt]
  · rw [ite_eq_right hy]

lemma jUp_self_of_bot {P : ℤ → WithBot ℝ} {m : Bool} {a : ℤ} (hP : P a = ⊥) :
    jUp m a P = P := by
  cases m with
  | true =>
    rw [show jUp true a P = PriceSample.launchArr a P from rfl]
    exact launchArr_self_of_bot hP
  | false =>
    rw [show jUp false a P = stayUp a P from rfl]
    exact stayUp_self_of_bot hP

/-- S translation commutes pointwise on pair images under ordered labels. -/
lemma S_pair_array {dA dJ : ℤ → WithBot ℝ} {bp : ℝ} {y : ℤ}
    (hOrd : LabelOrd (labOf dA dJ bp)) (hy : fOf dA dJ bp y ≠ ⊥) :
    stayUp (imgF (labOf dA dJ bp) y) (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp)) =
      PriceSample.shiftArr (stayUp y (fOf dA dJ bp)) (labOf dA dJ bp) := by
  funext x
  rcases labOf_cases_of_fOf_ne hy with ht | hf
  · have himg : imgF (labOf dA dJ bp) y = y - 1 := by simp [imgF, ht]
    rw [himg]
    have hnt_y : labOf dA dJ bp y ≠ some false := by rw [ht]; simp
    by_cases hx1 : x = y - 1
    · subst x
      have hP := P_eq_F_of_true (bp := bp) hOrd ht
      have hb1 : stayUp y (fOf dA dJ bp) (y - 1) = fOf dA dJ bp (y - 1) := stayUp_ne (by omega) _
      by_cases h1 : labOf dA dJ bp (y - 1) = some true
      · simp [stayUp, shiftArr_slots, h1, ht, hb1, P_eq_F_of_true hOrd ht]
      · have hnone : labOf dA dJ bp (y - 1) = none := lab_ne_true_of_not_true h1 (lab_not_false_left hOrd ht)
        have hfb : fOf dA dJ bp (y - 1) = ⊥ := fOf_eq_bot_of_lab_none hnone
        simp [stayUp, shiftArr_slots, h1, ht, hb1, hfb, P_eq_F_of_true hOrd ht]
    · by_cases hx2 : x = y
      · subst x
        have hne : y ≠ y - 1 := by omega
        have hs2 : stayUp y (fOf dA dJ bp) (y + 1) = fOf dA dJ bp (y + 1) := stayUp_ne (by omega) _
        simp [stayUp, shiftArr_slots, ht, hne, hs2]
      · have hne3 : x + 1 ≠ y := by omega
        simp [stayUp, shiftArr_slots, hx1, hx2, hne3]
  · have himg : imgF (labOf dA dJ bp) y = y := by simp [imgF, hf]
    have hnt : labOf dA dJ bp (y + 1) ≠ some true := by
      intro h; exact hOrd y (y + 1) (by omega) hf h
    have h1y : labOf dA dJ bp y ≠ some true := by rw [hf]; simp
    rw [himg]
    by_cases hx1 : x = y
    · subst x
      simp [stayUp, shiftArr_slots, hf, h1y, hnt, P_eq_F_of_false hOrd hf]
    · by_cases hx2 : x + 1 = y
      · have hxm : x = y - 1 := by omega
        subst x
        have hs1 : stayUp y (fOf dA dJ bp) (y - 1) = fOf dA dJ bp (y - 1) := stayUp_ne (by omega) _
        simp [stayUp, shiftArr_slots, hs1, hf, h1y, hnt]
      · have hne3 : x + 1 ≠ y := hx2
        simp [stayUp, shiftArr_slots, hx1, hne3]


lemma L1_at_zm1_is_true (hOrd : LabelOrd (labOf dA dJ bp))
    (ht : labOf dA dJ bp z = some true) :
    L1 dA dJ bp z (z - 1) = some true := by
  unfold L1
  rw [launchLab_left]
  by_cases hlt : fOf dA dJ bp (z - 1) < fOf dA dJ bp z
  · rw [ite_eq_left hlt, ht]
  · rw [ite_eq_right hlt]
    by_cases h1 : labOf dA dJ bp (z - 1) = some true
    · exact h1
    · exfalso
      have hnf : labOf dA dJ bp (z - 1) ≠ some false := by
        intro hf'
        exact hOrd (z - 1) z (by omega) hf' ht
      have hfb : fOf dA dJ bp (z - 1) = ⊥ :=
        fOf_eq_bot_of_lab_none (lab_ne_true_of_not_true h1 hnf)
      have huz : fOf dA dJ bp z ≠ ⊥ := fOf_ne_bot_of_lab_true ht
      apply hlt
      rw [hfb]
      exact lt_of_le_of_ne bot_le (Ne.symm huz)

lemma L1_at_z_is_true (ht : labOf dA dJ bp z = some true) :
    L1 dA dJ bp z z = some true := L1_z ht

lemma A1_out {dA dJ : ℤ → WithBot ℝ} {bp : ℝ} {z x : ℤ}
    (hOrd : LabelOrd (labOf dA dJ bp)) (ht : labOf dA dJ bp z = some true)
    (hf : labOf dA dJ bp (z + 1) = some false) (hx1 : x ≠ z) (hx2 : x ≠ z + 1) :
    PriceSample.launchArr (z - 1)
      (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp)) x =
      PriceSample.shiftArr (PriceSample.launchArr z (fOf dA dJ bp))
        (PriceSample.launchLab z (fOf dA dJ bp) (labOf dA dJ bp)) x := by
  have hPzm : PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp) (z - 1) =
      fOf dA dJ bp z := P_eq_F_of_true hOrd ht
  have hPzp : PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp) (z + 1) =
      fOf dA dJ bp (z + 1) := P_eq_F_of_false hOrd hf
  by_cases hzm : x = z - 1
  · have hL : PriceSample.launchArr (z - 1)
        (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp)) x = fOf dA dJ bp z + 1 := by
      rw [hzm, launchArr_at, hPzm]
    rw [hL, B1_unfold]
    have hL1 : L1 dA dJ bp z x = some true := by
      rw [hzm]; exact L1_at_zm1_is_true hOrd ht
    have hL2 : L1 dA dJ bp z (x + 1) = some true := by
      rw [hzm, show (z - 1 + 1 : ℤ) = z by ring]; exact L1_at_z_is_true ht
    rw [ite_eq_left hL1, ite_eq_left hL2]
    have hG2 : PriceSample.launchArr z (fOf dA dJ bp) (x + 1) = fOf dA dJ bp z + 1 := by
      rw [hzm, show (z - 1 + 1 : ℤ) = z by ring]; exact launchArr_at z _
    rw [hG2]
    simp
  · by_cases hzm2 : x = z - 2
    · have hL : PriceSample.launchArr (z - 1)
          (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp)) x =
          max (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp) x) (fOf dA dJ bp z) := by
        rw [hzm2]
        have hne := launchArr_ne_of_ne (a := z - 1) (y := z - 2)
          (by omega) (Or.inl (by omega))
          (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp))
        rw [hne, hPzm]
      rw [hL]
      conv_rhs => rw [B1_unfold x]
      have hxs : x + 1 = z - 1 := by omega
      have hL1 : L1 dA dJ bp z x = labOf dA dJ bp x := by
        unfold L1
        rw [hzm2]
        rw [show (z - 2 : ℤ) = z - 2 from rfl]
        exact launchLab_far _ _ (by omega) (by omega)
      have hL2 : L1 dA dJ bp z (x + 1) = some true := by
        rw [hxs]; exact L1_at_zm1_is_true hOrd ht
      rw [ite_eq_left hL2]
      have hG1 : PriceSample.launchArr z (fOf dA dJ bp) (x + 1) =
          max (fOf dA dJ bp (z - 1)) (fOf dA dJ bp z) := by
        rw [hxs]; exact G1_zm1
      rw [hG1]
      have hgx : PriceSample.launchArr z (fOf dA dJ bp) x = fOf dA dJ bp x := by
        rw [hzm2]
        exact launchArr_far (by omega) (by omega) (by omega) _
      rw [hL1, hgx]
      conv_lhs => lhs; rw [shiftArr_slots (F := fOf dA dJ bp) (lab := labOf dA dJ bp)]
      by_cases h1 : labOf dA dJ bp (z - 1) = some true
      · simp only [hxs, h1, reduceIte]
        ac_rfl
      · have hnone : labOf dA dJ bp (z - 1) = none := by
          apply lab_ne_true_of_not_true h1
          intro hfalse
          exact hOrd (z - 1) z (by omega) hfalse ht
        have hfb : fOf dA dJ bp (z - 1) = ⊥ := fOf_eq_bot_of_lab_none hnone
        simp only [hxs, h1, reduceIte, hfb]
        ac_rfl
    · -- far case: x ≠ z-2, x ≠ z-1, x ≠ z, x ≠ z+1:
      have hy1 : x ≠ z - 1 := by omega
      have hy2 : x ≠ (z - 1) - 1 := by omega
      have hy3 : x ≠ (z - 1) + 1 := by omega
      rw [launchArr_far hy1 hy2 hy3]
      conv_rhs => rw [B1_unfold x]
      have hgx : PriceSample.launchArr z (fOf dA dJ bp) x = fOf dA dJ bp x :=
        launchArr_far hx1 (by omega) (by omega) _
      have hgx1 : PriceSample.launchArr z (fOf dA dJ bp) (x + 1) = fOf dA dJ bp (x + 1) :=
        launchArr_far (by omega) (by omega) (by omega) _
      have hlx : L1 dA dJ bp z x = labOf dA dJ bp x := by
        unfold L1; exact launchLab_far _ _ hy1 hx2
      have hlx1 : L1 dA dJ bp z (x + 1) = labOf dA dJ bp (x + 1) := by
        unfold L1; exact launchLab_far _ _ (by omega) (by omega)
      rw [hgx, hgx1, hlx, hlx1, shiftArr_slots (F := fOf dA dJ bp) (x := x)]


lemma L2_zp2_ne (hOrd : LabelOrd (labOf dA dJ bp))
    (hf : labOf dA dJ bp (z + 1) = some false) :
    L2 dA dJ bp z (z + 2) ≠ some true := by
  have hform : L2 dA dJ bp z (z + 2) =
      if fOf dA dJ bp (z + 2) < fOf dA dJ bp (z + 1) then labOf dA dJ bp (z + 1)
        else labOf dA dJ bp (z + 2) := by
    unfold L2
    have h := launchLab_right (z + 1) (fOf dA dJ bp) (labOf dA dJ bp)
    have he : (z + 1 : ℤ) + 1 = z + 2 := by ring
    simpa [he] using h
  rw [hform, hf]
  by_cases hlt : fOf dA dJ bp (z + 2) < fOf dA dJ bp (z + 1)
  · rw [ite_eq_left hlt]; simp
  · rw [ite_eq_right hlt]
    have hnt := lab_not_true_right hOrd hf
    have he : z + 1 + 1 = z + 2 := by ring
    rw [he] at hnt
    exact hnt

lemma A2_out {dA dJ : ℤ → WithBot ℝ} {bp : ℝ} {z x : ℤ}
    (hOrd : LabelOrd (labOf dA dJ bp)) (ht : labOf dA dJ bp z = some true)
    (hf : labOf dA dJ bp (z + 1) = some false) (hx1 : x ≠ z - 1) (hx2 : x ≠ z) :
    PriceSample.launchArr (z + 1)
      (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp)) x =
      PriceSample.shiftArr (PriceSample.launchArr (z + 1) (fOf dA dJ bp))
        (PriceSample.launchLab (z + 1) (fOf dA dJ bp) (labOf dA dJ bp)) x := by
  have hPzp : PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp) (z + 1) =
      fOf dA dJ bp (z + 1) := P_eq_F_of_false hOrd hf
  by_cases hzp : x = z + 1
  · have hL : PriceSample.launchArr (z + 1)
        (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp)) x =
        fOf dA dJ bp (z + 1) + 1 := by
      rw [hzp, launchArr_at, hPzp]
    rw [hL, B2_unfold]
    have hL1 : L2 dA dJ bp z x = some false := by
      rw [hzp]; exact L2_zp1_eq hf
    have hL2 : L2 dA dJ bp z (x + 1) ≠ some true := by
      rw [hzp, show (z + 1 + 1 : ℤ) = z + 2 by ring]
      exact L2_zp2_ne hOrd hf
    rw [ite_eq_right (by rw [hL1]; simp : L2 dA dJ bp z x ≠ some true), ite_eq_right hL2]
    have hG1 : G2 dA dJ bp z x = fOf dA dJ bp (z + 1) + 1 := by
      rw [hzp]
      unfold G2
      exact launchArr_at (z + 1) _
    rw [hG1]
    simp
  · by_cases hzp2 : x = z + 2
    · have hL : PriceSample.launchArr (z + 1)
          (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp)) x =
          max (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp) x)
            (fOf dA dJ bp (z + 1)) := by
        rw [hzp2]
        have hne := launchArr_ne_of_ne (a := z + 1) (y := z + 2)
          (by omega) (Or.inr (by omega))
          (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp))
        rw [hne, hPzp]
      rw [hL]
      conv_rhs => rw [B2_unfold x]
      have hL1 : L2 dA dJ bp z x ≠ some true := by
        rw [hzp2]; exact L2_zp2_ne hOrd hf
      rw [ite_eq_right hL1]
      have hG1 : G2 dA dJ bp z x =
          max (fOf dA dJ bp (z + 2)) (fOf dA dJ bp (z + 1)) := by
        rw [hzp2]
        unfold G2
        exact launchArr_ne_of_ne (by omega : z + 2 ≠ z + 1) (Or.inr (by omega)) _
      rw [hG1]
      have hG2 : G2 dA dJ bp z (x + 1) = fOf dA dJ bp (x + 1) := by
        unfold G2
        exact launchArr_far (by omega) (by omega) (by omega) _
      have hL2 : L2 dA dJ bp z (x + 1) = labOf dA dJ bp (x + 1) := by
        unfold L2
        exact launchLab_far _ _ (by omega) (by omega)
      rw [hG2, hL2]
      conv_lhs => lhs; rw [shiftArr_slots (F := fOf dA dJ bp) (lab := labOf dA dJ bp)]
      have hxz2 : x = z + 2 := hzp2
      have h1ne : labOf dA dJ bp x ≠ some true := by
        intro h1
        exact hOrd (z + 1) x (by omega) hf h1
      have hg1 : fOf dA dJ bp (z + 2) = fOf dA dJ bp x := by rw [hzp2]
      rw [ite_eq_right h1ne, hg1]
      ac_rfl
    · -- far: x ∉ {z-1, z, z+1, z+2}
      rw [launchArr_far (a := z + 1) (y := x) (by omega) (by omega) (by omega)]
      conv_rhs => rw [B2_unfold x]
      have hG1 : G2 dA dJ bp z x = fOf dA dJ bp x := by
        unfold G2
        exact launchArr_far (a := z + 1) (y := x) (by omega) (by omega) (by omega) _
      have hG2 : G2 dA dJ bp z (x + 1) = fOf dA dJ bp (x + 1) := by
        unfold G2
        exact launchArr_far (by omega) (by omega) (by omega) _
      have hL1 : L2 dA dJ bp z x = labOf dA dJ bp x := by
        unfold L2; exact launchLab_far _ _ (by omega) (by omega)
      have hL2 : L2 dA dJ bp z (x + 1) = labOf dA dJ bp (x + 1) := by
        unfold L2; exact launchLab_far _ _ (by omega) (by omega)
      rw [hG1, hG2, hL1, hL2, shiftArr_slots (F := fOf dA dJ bp) (x := x)]


lemma gSup_mono_of_le {F G H : ℤ → WithBot ℝ}
    (hFfin : (Set.range (fun y => F y + H y)).Finite)
    (hGfin : (Set.range (fun y => G y + H y)).Finite)
    (hFG : ∀ y, F y ≤ G y) : gSup F H ≤ gSup G H := by
  unfold gSup
  apply csSup_le (Set.range_nonempty _)
  rintro z ⟨y, rfl⟩
  exact le_trans (add_le_add (hFG y) le_rfl)
    (le_csSup hGfin.bddAbove (Set.mem_range_self y))

lemma K1_max_identity {dA dJ : ℤ → WithBot ℝ} {bp : ℝ} {z : ℤ} {H : ℤ → WithBot ℝ}
    (hOrd : LabelOrd (labOf dA dJ bp)) (ht : labOf dA dJ bp z = some true)
    (hf : labOf dA dJ bp (z + 1) = some false)
    (huw : fOf dA dJ bp z ≠ fOf dA dJ bp (z + 1))
    (hAfin : (Set.range (fun y =>
      PriceSample.launchArr (z - 1)
        (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp)) y + H y)).Finite)
    (hBfin : (Set.range (fun y =>
      PriceSample.shiftArr (PriceSample.launchArr z (fOf dA dJ bp))
        (PriceSample.launchLab z (fOf dA dJ bp) (labOf dA dJ bp)) y + H y)).Finite) :
    gSup (PriceSample.launchArr (z - 1)
        (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp))) H =
      max (min (fOf dA dJ bp z) (fOf dA dJ bp (z + 1)) +
          H (if fOf dA dJ bp (z + 1) < fOf dA dJ bp z then z + 1 else z))
        (gSup (PriceSample.shiftArr (PriceSample.launchArr z (fOf dA dJ bp))
          (PriceSample.launchLab z (fOf dA dJ bp) (labOf dA dJ bp))) H) := by
  classical
  have hAat_z := A1_at_z (dA := dA) (dJ := dJ) (bp := bp) ht hf hOrd
  have hAat_w := A1_at_zp1 (dA := dA) (dJ := dJ) (bp := bp) hf hOrd
  have hBA : ∀ y, PriceSample.shiftArr (PriceSample.launchArr z (fOf dA dJ bp))
        (PriceSample.launchLab z (fOf dA dJ bp) (labOf dA dJ bp)) y ≤
      PriceSample.launchArr (z - 1)
        (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp)) y := by
    intro y
    by_cases hyz : y = z
    · rw [hyz, hAat_z]
      exact B1_le_at_z ht hf
    · by_cases hyw : y = z + 1
      · rw [hyw, hAat_w]
        exact B1_le_at_zp1 hOrd ht hf
      · exact le_of_eq (A1_out hOrd ht hf hyz hyw).symm
  have hG_le := gSup_mono_of_le (F := PriceSample.shiftArr (PriceSample.launchArr z (fOf dA dJ bp))
      (PriceSample.launchLab z (fOf dA dJ bp) (labOf dA dJ bp)))
    (G := PriceSample.launchArr (z - 1) (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp)))
    hBfin hAfin hBA
  have hGle_csSup (y : ℤ) : PriceSample.shiftArr (PriceSample.launchArr z (fOf dA dJ bp))
        (PriceSample.launchLab z (fOf dA dJ bp) (labOf dA dJ bp)) y + H y ≤
      gSup (PriceSample.shiftArr (PriceSample.launchArr z (fOf dA dJ bp))
        (PriceSample.launchLab z (fOf dA dJ bp) (labOf dA dJ bp))) H :=
    le_csSup hBfin.bddAbove (Set.mem_range_self y)
  apply le_antisymm
  · change sSup (Set.range _) ≤ _
    apply csSup_le (Set.range_nonempty _)
    rintro z0 ⟨y, rfl⟩
    simp only
    by_cases hyz : y = z
    · subst y
      rw [hAat_z]
      by_cases hgt : fOf dA dJ bp (z + 1) < fOf dA dJ bp z
      · rw [ite_eq_left hgt, min_eq_right hgt.le]
        exact le_trans (add_le_add (B1_ge_at_z ht hf hgt) le_rfl)
          (le_trans (hGle_csSup _) (le_max_right _ _))
      · rw [ite_eq_right hgt]
        have hmin : min (fOf dA dJ bp z) (fOf dA dJ bp (z + 1)) = fOf dA dJ bp z :=
          min_eq_left (le_of_not_gt hgt)
        rw [hmin]
        exact le_max_left _ _
    · by_cases hyw : y = z + 1
      · subst y
        rw [hAat_w]
        by_cases hgt : fOf dA dJ bp (z + 1) < fOf dA dJ bp z
        · rw [ite_eq_left hgt, min_eq_right hgt.le]
          exact le_max_left _ _
        · rw [ite_eq_right hgt]
          have hlt : fOf dA dJ bp z < fOf dA dJ bp (z + 1) :=
            lt_of_le_of_ne (le_of_not_gt hgt) huw
          exact le_trans (add_le_add (B1_ge_at_zp1 ht hf hlt) le_rfl)
            (le_trans (hGle_csSup _) (le_max_right _ _))
      · rw [A1_out hOrd ht hf hyz hyw]
        exact le_trans (hGle_csSup y) (le_max_right _ _)
  · apply max_le
    · -- v ≤ gSup A1 H:
      by_cases hgt : fOf dA dJ bp (z + 1) < fOf dA dJ bp z
      · rw [ite_eq_left hgt, min_eq_right hgt.le]
        have hmem := le_csSup hAfin.bddAbove (Set.mem_range_self (z + 1))
        change PriceSample.launchArr (z - 1)
          (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp)) (z + 1) + H (z + 1) ≤
          sSup (Set.range _) at hmem
        rw [hAat_w] at hmem
        exact hmem
      · rw [ite_eq_right hgt, min_eq_left (le_of_not_gt hgt)]
        have hmem := le_csSup hAfin.bddAbove (Set.mem_range_self z)
        change PriceSample.launchArr (z - 1)
          (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp)) z + H z ≤
          sSup (Set.range _) at hmem
        rw [hAat_z] at hmem
        exact hmem
    · exact hG_le

lemma K2_max_identity {dA dJ : ℤ → WithBot ℝ} {bp : ℝ} {z : ℤ} {H : ℤ → WithBot ℝ}
    (hOrd : LabelOrd (labOf dA dJ bp)) (ht : labOf dA dJ bp z = some true)
    (hf : labOf dA dJ bp (z + 1) = some false)
    (huw : fOf dA dJ bp z ≠ fOf dA dJ bp (z + 1))
    (hAfin : (Set.range (fun y =>
      PriceSample.launchArr (z + 1)
        (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp)) y + H y)).Finite)
    (hBfin : (Set.range (fun y =>
      PriceSample.shiftArr (PriceSample.launchArr (z + 1) (fOf dA dJ bp))
        (PriceSample.launchLab (z + 1) (fOf dA dJ bp) (labOf dA dJ bp)) y + H y)).Finite) :
    gSup (PriceSample.launchArr (z + 1)
        (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp))) H =
      max (min (fOf dA dJ bp z) (fOf dA dJ bp (z + 1)) +
          H (if fOf dA dJ bp (z + 1) < fOf dA dJ bp z then z else z - 1))
        (gSup (PriceSample.shiftArr (PriceSample.launchArr (z + 1) (fOf dA dJ bp))
          (PriceSample.launchLab (z + 1) (fOf dA dJ bp) (labOf dA dJ bp))) H) := by
  classical
  have hAat_u := A2_at_zm1 (dA := dA) (dJ := dJ) (bp := bp) ht hOrd
  have hAat_w := A2_at_z (dA := dA) (dJ := dJ) (bp := bp) ht hf hOrd
  have hBA : ∀ y, PriceSample.shiftArr (PriceSample.launchArr (z + 1) (fOf dA dJ bp))
        (PriceSample.launchLab (z + 1) (fOf dA dJ bp) (labOf dA dJ bp)) y ≤
      PriceSample.launchArr (z + 1)
        (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp)) y := by
    intro y
    by_cases hyu : y = z - 1
    · rw [hyu, hAat_u]
      exact B2_le_at_zm1 hOrd ht hf
    · by_cases hyw : y = z
      · rw [hyw, hAat_w]
        exact B2_le_at_z ht hf
      · exact le_of_eq (A2_out hOrd ht hf hyu hyw).symm
  have hG_le := gSup_mono_of_le (F := PriceSample.shiftArr (PriceSample.launchArr (z + 1) (fOf dA dJ bp))
      (PriceSample.launchLab (z + 1) (fOf dA dJ bp) (labOf dA dJ bp)))
    (G := PriceSample.launchArr (z + 1) (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp)))
    hBfin hAfin hBA
  have hGle_csSup (y : ℤ) : PriceSample.shiftArr (PriceSample.launchArr (z + 1) (fOf dA dJ bp))
        (PriceSample.launchLab (z + 1) (fOf dA dJ bp) (labOf dA dJ bp)) y + H y ≤
      gSup (PriceSample.shiftArr (PriceSample.launchArr (z + 1) (fOf dA dJ bp))
        (PriceSample.launchLab (z + 1) (fOf dA dJ bp) (labOf dA dJ bp))) H :=
    le_csSup hBfin.bddAbove (Set.mem_range_self y)
  apply le_antisymm
  · change sSup (Set.range _) ≤ _
    apply csSup_le (Set.range_nonempty _)
    rintro z0 ⟨y, rfl⟩
    simp only
    by_cases hyu : y = z - 1
    · subst y
      rw [hAat_u]
      by_cases hgt : fOf dA dJ bp (z + 1) < fOf dA dJ bp z
      · rw [ite_eq_left hgt, min_eq_right hgt.le]
        exact le_trans (add_le_add (B2_ge_at_zm1 ht hf hgt) le_rfl)
          (le_trans (hGle_csSup _) (le_max_right _ _))
      · rw [ite_eq_right hgt, min_eq_left (le_of_not_gt hgt)]
        exact le_max_left _ _
    · by_cases hyw : y = z
      · subst y
        rw [hAat_w]
        by_cases hgt : fOf dA dJ bp (z + 1) < fOf dA dJ bp z
        · rw [ite_eq_left hgt, min_eq_right hgt.le]
          exact le_max_left _ _
        · rw [ite_eq_right hgt]
          have hlt : fOf dA dJ bp z < fOf dA dJ bp (z + 1) :=
            lt_of_le_of_ne (le_of_not_gt hgt) huw
          exact le_trans (add_le_add (B2_ge_at_z ht hf hlt) le_rfl)
            (le_trans (hGle_csSup _) (le_max_right _ _))
      · rw [A2_out hOrd ht hf hyu hyw]
        exact le_trans (hGle_csSup y) (le_max_right _ _)
  · apply max_le
    · by_cases hgt : fOf dA dJ bp (z + 1) < fOf dA dJ bp z
      · rw [ite_eq_left hgt, min_eq_right hgt.le]
        have hmem := le_csSup hAfin.bddAbove (Set.mem_range_self z)
        change PriceSample.launchArr (z + 1)
          (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp)) z + H z ≤
          sSup (Set.range _) at hmem
        rw [hAat_w] at hmem
        exact hmem
      · rw [ite_eq_right hgt, min_eq_left (le_of_not_gt hgt)]
        have hmem := le_csSup hAfin.bddAbove (Set.mem_range_self (z - 1))
        change PriceSample.launchArr (z + 1)
          (PriceSample.shiftArr (fOf dA dJ bp) (labOf dA dJ bp)) (z - 1) + H (z - 1) ≤
          sSup (Set.range _) at hmem
        rw [hAat_u] at hmem
        exact hmem
    · exact hG_le

end TetrominoDeposition.Exchange.PriceIdentity
