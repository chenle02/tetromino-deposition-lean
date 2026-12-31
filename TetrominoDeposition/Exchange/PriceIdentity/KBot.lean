/-
Le Chen. Shifted-array maxima gSup and K (T after shift on the shifted array), their
finiteness and non-bottom properties, and the transpose bridge to gBot and launchArr on the
unshifted F.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.ShiftMaxAlg
public import TetrominoDeposition.Exchange.PriceIdentity.UnshiftedMax

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

/-- `sSup` over sites of `F y + H y` in `WithBot ℝ`. -/
def gSup (F H : ℤ → WithBot ℝ) : WithBot ℝ :=
  sSup (Set.range (fun y => F y + H y))

lemma range_add_left_finite {F : ℤ → WithBot ℝ} (H : ℤ → WithBot ℝ)
    (hF : {z : ℤ | F z ≠ ⊥}.Finite) : (Set.range (fun y => F y + H y)).Finite := by
  apply range_finite_of_support_finite
  apply hF.subset
  intro y hy
  intro hbot
  apply hy
  rw [hbot, WithBot.bot_add]

lemma gSup_range_finite {F : ℤ → WithBot ℝ} (H : ℤ → WithBot ℝ)
    (hF : {z : ℤ | F z ≠ ⊥}.Finite) : (Set.range (fun y => F y + H y)).Finite :=
  range_add_left_finite H hF

lemma launchArr_support_subset {F : ℤ → WithBot ℝ} {S : Set ℤ}
    (hsub : ∀ z, F z ≠ ⊥ → z ∈ S) (a : ℤ) :
    {z : ℤ | PriceSample.launchArr a F z ≠ ⊥} ⊆
      S ∪ ({a - 1, a, a + 1} : Set ℤ) := by
  intro z hz
  change PriceSample.launchArr a F z ≠ ⊥ at hz
  by_cases h1 : z = a
  · simp [Set.mem_union, Set.mem_insert_iff, h1]
  · by_cases h2 : z = a - 1 ∨ z = a + 1
    · by_cases hf : F z = ⊥
      · have hz' : max (F z) (F a) ≠ ⊥ := by
          rwa [launchArr_ne_of_ne h1 h2] at hz
        rw [hf] at hz'
        simp at hz'
        right
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      · left
        exact hsub z hf
    · rw [launchArr_far h1 (by tauto) (by tauto)] at hz
      left
      exact hsub z hz

lemma launchArr_support_finite {F : ℤ → WithBot ℝ}
    (hF : {z : ℤ | F z ≠ ⊥}.Finite) (a : ℤ) :
    {z : ℤ | PriceSample.launchArr a F z ≠ ⊥}.Finite := by
  apply (hF.union (((Set.finite_singleton (a + 1)).insert a).insert (a - 1))).subset
  simpa using launchArr_support_subset (S := {z : ℤ | F z ≠ ⊥})
    (fun z hz => hz) a

lemma shiftArr_support_subset {F : ℤ → WithBot ℝ} {lab : ℤ → Option Bool} {S : Set ℤ}
    (hsub : ∀ z, F z ≠ ⊥ → z ∈ S) :
    {z : ℤ | PriceSample.shiftArr F lab z ≠ ⊥} ⊆
      S ∪ (fun z => z - 1) '' S := by
  intro x hx
  change PriceSample.shiftArr F lab x ≠ ⊥ at hx
  unfold PriceSample.shiftArr at hx
  by_cases h1 : lab x = some true
  · rw [ite_eq_left h1] at hx
    by_cases h3 : lab (x + 1) = some true
    · rw [ite_eq_left h3] at hx
      right
      exact ⟨x + 1, hsub _ (by simpa using hx), by ring⟩
    · rw [ite_eq_right h3] at hx
      simp at hx
  · by_cases h3 : lab (x + 1) = some true
    · rw [ite_eq_right h1, ite_eq_left h3] at hx
      by_cases hfx : F x = ⊥
      · have hx' : F (x + 1) ≠ ⊥ := by
          rw [hfx] at hx
          simpa using hx
        exact Or.inr ⟨x + 1, hsub _ hx', by ring⟩
      · exact Or.inl (hsub x hfx)
    · rw [ite_eq_right h1, ite_eq_right h3] at hx
      exact Or.inl (hsub x (by simpa using hx))

/-- Shifted arrival array `\widehat F` (`shiftArr` of `fArr` with labels `labAt`). -/
def PArr (n : Counts) (b : Bits) (r hor : Time) (l : Ordered.Offers) (bp : ℝ) :
    ℤ → WithBot ℝ :=
  PriceSample.shiftArr (PriceSample.fArr n b r hor l bp)
    (PriceSample.labAt n b r hor l bp)

lemma pArr_support_finite {n : Counts} {b : Bits} (hn : good n) (r hor : Time)
    (l : Ordered.Offers) (bp : ℝ) :
    {z : ℤ | PArr n b r hor l bp z ≠ ⊥}.Finite := by
  have hS := PriceTable.fArr_support_finite_all (b := b) hn r hor l bp
  apply ((hS.union (hS.image (fun z => z - 1)))).subset
  exact shiftArr_support_subset (S := {z : ℤ | PriceSample.fArr n b r hor l bp z ≠ ⊥})
    (fun z hz => hz)

/-- Shifted maximum `gBot` written as `gSup` of `PArr` and `hMax`. -/
lemma gBot_eq_gSup (n : Counts) (b : Bits) (r hor : Time) (l : Ordered.Offers) (bp : ℝ) :
    gBot n b r hor l bp = gSup (PArr n b r hor l bp) (PriceSample.hMax n b r) := rfl

/-- `K_bot` for launch at `ell` after translation on array `F` with labels `lab`
and continuation `H`: `\max_y (launchArr ell (shiftArr F lab) y + H y)`. -/
def kSup (F H : ℤ → WithBot ℝ) (lab : ℤ → Option Bool) (ell : ℤ) : WithBot ℝ :=
  gSup (PriceSample.launchArr ell (PriceSample.shiftArr F lab)) H

lemma kSup_range_finite {F H : ℤ → WithBot ℝ} {lab : ℤ → Option Bool}
    (hF : {z : ℤ | F z ≠ ⊥}.Finite) (ell : ℤ) :
    (Set.range (fun y => PriceSample.launchArr ell
      (PriceSample.shiftArr F lab) y + H y)).Finite := by
  apply gSup_range_finite
  apply launchArr_support_finite
  apply (hF.union (hF.image (fun z => z - 1))).subset
  exact shiftArr_support_subset (S := {z : ℤ | F z ≠ ⊥}) (fun z hz => hz)

lemma gSup_ne_bot_of_some {F H : ℤ → WithBot ℝ} {y : ℤ}
    (hF : F y ≠ ⊥) (hH : H y ≠ ⊥) (hfin : (Set.range (fun y => F y + H y)).Finite) :
    gSup F H ≠ ⊥ := by
  intro hbot
  have hle : F y + H y ≤ gSup F H := le_csSup hfin.bddAbove ⟨y, rfl⟩
  rw [hbot] at hle
  have hsum : F y + H y ≠ ⊥ := by
    intro hs
    have : F y = ⊥ ∨ H y = ⊥ := by
      cases F y <;> cases H y <;> simp_all
    tauto
  exact hsum (le_bot_iff.mp hle)

/-- Real value of `gBot` (`unbotD 0`) on `good` cuts `r ≤ hor`. -/
def gBase (n : Counts) (b : Bits) (r hor : Time) (l : Ordered.Offers) (bp : ℝ) : ℝ :=
  WithBot.unbotD 0 (gBot n b r hor l bp)

/-- Real value of `K` after-shift maximum at `lSite` for arbitrary continuation `H`. -/
def kValOf (n : Counts) (b : Bits) (r hor : Time) (l : Ordered.Offers) (bp : ℝ)
    (H : ℤ → WithBot ℝ) (lSite : ℤ) : ℝ :=
  WithBot.unbotD 0 (kSup (PriceSample.fArr n b r hor l bp) H
    (PriceSample.labAt n b r hor l bp) lSite)

/-- Transpose bridge: continuation E-update at `a` on `P = shiftArr F lab` has the
same `gSup` as `launchArr a` applied to `P` with the old continuation `H0`. -/
lemma gSup_eq_kSup_eHnew {F H H0 : ℤ → WithBot ℝ} {lab : ℤ → Option Bool} {a : ℤ}
    (hF : {z : ℤ | F z ≠ ⊥}.Finite)
    (hH : ∀ y, y ≠ a → H y = H0 y)
    (ha : H a = max (H0 a + 1) (max (H0 (a - 1)) (H0 (a + 1)))) :
    gSup (PriceSample.shiftArr F lab) H = kSup F H0 lab a := by
  have he : eHnew a H0 = H := by
    funext y
    by_cases hy : y = a
    · subst y; simp [eHnew, ha]
    · simp [eHnew, hy, hH y hy]
  have hsh : {z : ℤ | PriceSample.shiftArr F lab z ≠ ⊥}.Finite := by
    apply (hF.union (hF.image (fun z => z - 1))).subset
    exact shiftArr_support_subset (fun z hz => hz)
  have h1 := sSup_eHnew_transpose (P := PriceSample.shiftArr F lab) (H0 := H0) a
    (gSup_range_finite (eHnew a H0) hsh).bddAbove
    (kSup_range_finite (lab := lab) (H := H0) hF a).bddAbove
  rw [he] at h1
  unfold kSup gSup
  exact h1

end TetrominoDeposition.Exchange.PriceIdentity
