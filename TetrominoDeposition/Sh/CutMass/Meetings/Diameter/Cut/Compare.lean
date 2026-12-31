/- Le Chen. IV.3. Square decisions pay one for every step. Adapted from this repository's
Shells/Diameter. Source modules: Association, Compare, TrialTail. Book, Chapters 16 and 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Cut.Data
public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Cut.Frame
public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Cut.Insertion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Ramp.Cut

open Shells hiding Scores Contender Maximum Attained
open Cell (AxisZ)
open Shells.Variables (Scales)
open Anchor (pay)
open Refill (cost)
open Shells.Diameter (Layout Region ClockLaw panel slab trialRegion trial_inside site_finite trials_card centered concentration colourTrial trial_apart)

universe u

section

variable {Ω : Type u} [MeasurableSpace Ω] (D : Data Ω)
  {E V Y : Set AxisZ} {R : Region} {p : ℝ}

lemma Data.ramp (hr : R.lo < R.hi) (hf : R.sites.Finite)
    (he : MeasurableSet E) (hy : MeasurableSet Y) (hv : MeasurableSet V)
    (hl : R.Local (fun X => X ∈ E)) (hi : R.Increasing E)
    (hu : R.Increasing (Y ∪ V)) (hp : p ≤ D.μ.real E)
    (h : ∀ X, RegularAxis X → X ∈ E → X ∈ V → X ∈ Y) :
    p * D.μ.real (V \ Y) ≤ D.μ.real (E ∩ Y) - D.μ.real E * D.μ.real Y := by
  have ha := D.clocks.association R hr hf E (Y ∪ V) he (hy.union hv) hl hi hu
  have heq : D.μ.real (E ∩ (Y ∪ V)) = D.μ.real (E ∩ Y) := by
    rw [D.transport (he.inter (hy.union hv)),D.transport (he.inter hy)]
    apply measureReal_congr
    filter_upwards [D.support] with ω hω
    constructor
    · rintro ⟨he',hy'|hv'⟩
      · exact ⟨he',hy'⟩
      · exact ⟨he',h _ hω.1 he' hv'⟩
    · exact fun ⟨e,y⟩ => ⟨e,.inl y⟩
  have hu' : D.μ.real (Y ∪ V) = D.μ.real Y + D.μ.real (V \ Y) := by
    rw [show Y ∪ V = Y ∪ (V \ Y) by ext; simp]
    exact measureReal_union (Set.disjoint_left.mpr fun _ hy' h => h.2 hy') (hv.diff hy)
  rw [heq,hu',mul_add] at ha
  exact (mul_le_mul_of_nonneg_right hp measureReal_nonneg).trans
    (le_sub_iff_add_le'.mpr ha)

end

namespace Frame

variable {Ω : Type u} [MeasurableSpace Ω] (D : Data Ω)
  {F : Frame} {f : Price} {floor : Option ℝ} {i : ℕ × ℤ} {j : ℤ}
  {E V Y : Set AxisZ} {p d t₀ : ℝ} {N : ℕ}

def region (F : Frame) (d : ℝ) (j : ℤ) :=
  trialRegion F.u F.t F.W d (j*F.R)

def success (F : Frame) (d : ℝ) (j : ℤ) (i : ℕ × ℤ) :=
  Gain F.S F.v (F.u+i.1*F.t) F.t (j*F.R+i.2*F.W) (F.K+4) (F.K+5) d

lemma Ready.duration (hF : F.Ready) : 0 < F.t :=
  hF.s_pos.trans_le hF.t_ge

lemma Ready.increasing (hF : F.Ready) (hd : 2*d*F.W ≤ F.R) (hi : i ∈ F.tests)
    (hy : Reads (F.leads f floor j) Y) (hv : Reads (F.bridge f floor j i) V)
    (hcut : ∀ X, RegularAxis X → Cutting X) :
    (F.region d j i).Increasing (Y ∪ V) := by
  intro X X' hX hX' t ht z hz hquiet hnew hh
  obtain ⟨h₁,h₂⟩ := trial_inside (u := F.u) (z := j*F.R) hF.W_pos hF.duration hd hi
  have ht' := h₁ (Ioo_subset_Icc_self ht)
  have hz' := h₂ hz
  rcases hh with hh|hh
  · exact .inl ((hy.2 _ hX').mpr (Leads.persist ((hy.2 _ hX).mp hh)
      (hcut _ hX) (hcut _ hX') ht' hz' hquiet hnew))
  · exact .inr ((hv.2 _ hX').mpr (Bridge.persist ((hv.2 _ hX).mp hh) ht' hz' ht hnew))

lemma Ready.compare (hF : F.Ready) (hd : 2*d*F.W ≤ F.R) (hi : i ∈ F.tests)
    (hy : Reads (F.leads f floor j) Y) (hv : Reads (F.bridge f floor j i) V)
    (he : Reads (F.success d j i) E)
    (hl : (F.region d j i).Local (fun X => X ∈ E))
    (hin : (F.region d j i).Increasing E) (hp : p ≤ D.μ.real E) :
    p * D.μ.real (V \ Y) ≤ D.μ.real (E ∩ Y) - D.μ.real E * D.μ.real Y := by
  refine D.ramp (R := F.region d j i) (lt_add_of_pos_right _ hF.duration)
    (site_finite _ _) he.1 hy.1 hv.1 hl hin (hF.increasing hd hi hy hv D.cut) hp ?_
  intro X hX hE hV
  exact (hy.2 _ hX).mpr
    (Bridge.leads (D.cut X hX) ((hv.2 X hX).mp hV) ((he.2 X hX).mp hE))

end Frame

namespace Frame

variable {Ω : Type u} [MeasurableSpace Ω] (D : Data Ω)
  {F : Frame} {f : Price} {floor : Option ℝ} {i : ℕ × ℤ} {j : ℤ}
  {E V Y : Set AxisZ} {p d t₀ : ℝ} {N : ℕ}

abbrev size (F : Frame) : ℝ := 8*(F.m:ℝ)*F.R/F.W

lemma Ready.size_le (hF : F.Ready) : (F.tests.card:ℝ) ≤ F.size :=
  trials_card F.m hF.W_pos hF.wide

lemma Ready.size_pos (hF : F.Ready) : 0 < F.size := by
  have hm : (0:ℝ) < F.m := Nat.cast_pos.mpr hF.one
  have hR := (mul_pos zero_lt_two hF.W_pos).trans_le hF.wide
  exact div_pos (mul_pos (mul_pos (by norm_num) hm) hR) hF.W_pos

lemma Ready.trial_tail (hF : F.Ready) (hN : 0 < N) (hd : 2*d < (N:ℝ))
    (j : ℤ) (E : ℕ × ℤ → Set AxisZ)
    (he : ∀ i, MeasurableSet (E i))
    (hl : ∀ i, (F.region d j i).Local (fun X => X ∈ E i))
    {t : ℝ} (ht : 0 < t) :
    D.μ.real {X | t ≤ ∑ i ∈ F.tests, centered D.μ (E i) X} ≤
      N * Real.exp (-(t^2/(2*N^2*F.size))) := by
  refine concentration D.clocks F.tests (F.region d j) E N (colourTrial N hN) hN
    (fun i _ => lt_add_of_pos_right _ hF.duration) (fun i _ => he i)
    (fun i _ => hl i) ?_ ht hF.size_pos hF.size_le
  exact fun _ _ _ _ hne he => trial_apart hF.W_pos hF.duration hd hN hne he

end Frame

end TetrominoDeposition.Sh.Ramp.Cut
