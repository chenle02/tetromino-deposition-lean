/-
Le Chen. IV.3. Book, Chapter 20. Adapted for upright payment from Shells/Diameter (Frame,
Association, Compare, Supply, Bad).
-/
module

public import TetrominoDeposition.Shells.Diameter.Proof
public import TetrominoDeposition.Sh.UprightDiameter.Threshold
public import TetrominoDeposition.Sh.UprightDiameter.BinGroups
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Priced.Core

open Shells
open Cell (AxisZ)
open Variables (Scales)
open Diameter hiding Hits WideAt Wide Ordinary Gain ConfinedGain Bins Uniform

section

/-- The deterministic parameters at one cut. Bins and box centres
can use the same range of integer indices. -/
structure Window where
  S : Scales
  v : ℝ
  a : ℝ
  T : ℝ
  s : ℝ
  c : Layer
  u : ℝ
  t : ℝ
  m : ℕ
  K : ℝ
  R : ℝ
  w : ℝ
  L : ℝ
  G : ℝ

namespace Window

variable (F : Window)

abbrev W := F.S.W F.t
abbrev b := F.S.B F.t
def boxes := grid F.G
def tests := trials F.m F.R F.W
def box (j : ℤ) : Region :=
  ⟨F.u,F.u+F.m*F.t,siteWindow (j*F.R) (3*F.R)⟩

def leads (f : Price) (floor : Option ℝ) (j : ℤ) :=
  Leads F.a F.T f (F.box j) floor F.b

def bridge (f : Price) (floor : Option ℝ) (j : ℤ) (i : ℕ × ℤ) :=
  Bridge F.a F.T f (F.box j) floor F.b (F.u+i.1*F.t) F.t
    (siteWindow (j*F.R+i.2*F.W) ((F.K+4)*F.W)) (F.v*F.t+(F.K+5)*F.b)

/-- The two possible reasons to compare scores at the cut. -/
def failure {n : ℕ} (l : Layout n) (r : Fin n → ℝ) (floor : Option ℝ) :=
  match floor with
  | some z => Hits F.a F.T (F.S.B F.s) l (r,z)
  | none => WideAt F.a F.T (F.S.B F.s) F.w F.c l r

def usable (X : AxisZ) : Prop :=
  ∀ p : ℕ → History, (∀ j < F.m, Diameter.panel (F.u+j*F.t) F.t X (p j)) →
    (∀ j, j+1 < F.m → (p j).finish = (p (j+1)).start) →
    ⌊((p 0).start:ℝ)/F.W⌋ ∈ F.boxes →
    (∑ j ∈ Finset.range F.m, cost F.v (p j)) ≤ F.m*F.b →
    ∃ J : Finset ℕ, J ⊆ Finset.range F.m ∧ F.m ≤ 2*J.card ∧
      ∀ j ∈ J, |((p j).displacement:ℝ)| ≤ F.K*F.W ∧ -(F.K*F.b) ≤ cost F.v (p j)

def controlled (f : Price) (X : AxisZ) : Prop :=
  ∀ p, Qualified (slab F.a F.T X) f (F.S.B F.s) p →
    Portions F.S F.v F.s F.L p

structure Ready : Prop where
  s_pos : 0 < F.s
  t_ge : F.s ≤ F.t
  one : 1 ≤ F.m
  sB : 0 < F.S.B F.s
  W_pos : 0 < F.W
  wide : 2*F.W ≤ F.R
  small : 6*F.R ≤ F.w
  slack : 4*F.S.B F.s ≤ F.b
  range_le : F.L*F.S.W (F.m*F.t) ≤ F.R
  cost_le : F.L*F.S.B (F.m*F.t) ≤ F.m*F.b
  left : F.a ≤ F.u
  right : F.u+F.m*F.t ≤ F.a+F.T
  cut : F.c ∈ Icc (before F.u) (after (F.u+F.m*F.t))
  layer : IsLayer none F.c
  G_ge : 1 ≤ F.G

end Window

end

section

universe u

variable {Ω : Type u} [MeasurableSpace Ω] (D : Basis Ω)
  {E V Y : Set AxisZ} {R : Region} {p : ℝ}

lemma site_finite (z w : ℝ) : (siteWindow z w).Finite := by
  refine (grid (|z| + w)).finite_toSet.subset fun i hi => grid_mem.mpr ?_
  change |(i:ℝ)-z| ≤ w at hi
  rw [abs_le] at hi ⊢
  exact ⟨by linarith [neg_le_abs z],by linarith [le_abs_self z]⟩

/-- Apply association before any selection of paths or panels.
The indicator of the union is increasing in the test rectangle.
On a successful test it agrees with the indicator of the lead. -/
lemma Basis.ramp (hr : R.lo < R.hi) (hf : R.sites.Finite)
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

section

universe u

namespace Window

variable {Ω : Type u} [MeasurableSpace Ω] (D : Basis Ω)
  {F : Window} {f : Price} {floor : Option ℝ} {i : ℕ × ℤ} {j : ℤ}
  {E V Y : Set AxisZ} {p d t₀ : ℝ} {N : ℕ}

def region (F : Window) (d : ℝ) (j : ℤ) :=
  trialRegion F.u F.t F.W d (j*F.R)

def success (F : Window) (d : ℝ) (j : ℤ) (i : ℕ × ℤ) :=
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

end Window

end

section

universe u

namespace Window

variable {Ω : Type u} [MeasurableSpace Ω] (D : Basis Ω)
  {F : Window} {f : Price} {floor : Option ℝ} {i : ℕ × ℤ} {j : ℤ}
  {E V Y : Set AxisZ} {p d t₀ : ℝ} {N : ℕ}

/-- The two uses of line estimates at panel length t.
The constants are uniform over all the frames of that length. -/
def Tests (D : Basis Ω) (F : Window) (d p : ℝ) : Prop :=
  ∀ j i, ∃ E, Reads (F.success d j i) E ∧
    (F.region d j i).Local (fun X => X ∈ E) ∧
    (F.region d j i).Increasing E ∧ p ≤ D.μ.real E

def Rare (D : Basis Ω) (F : Window) : Prop :=
  D.law.real {ω | ¬ F.usable (D.read ω)} ≤
    F.boxes.card * Real.exp (-(F.m:ℝ))

end Window

namespace Basis

variable {Ω : Type*} [MeasurableSpace Ω] (D : Basis Ω)

lemma panel_supply :
    ∃ (K d p t₀ : ℝ) (N : ℕ), 1 ≤ K ∧ 1 ≤ d ∧ 0 < p ∧ D.S.t₀ ≤ t₀ ∧
      0 < N ∧ 2*d < (N:ℝ) ∧
      ∀ F : Window, F.S = D.S → F.v = D.v → F.K = K → t₀ ≤ F.t →
        Window.Tests D F d p ∧ Window.Rare D F := by
  obtain ⟨K,t₁,hK,ht₁,hbin⟩ := D.bins_usable
  obtain ⟨d,p,t₂,hd,hp,ht₂,htest⟩ := D.gain (K+4) (K+5)
    (by linarith only [hK]) (by linarith only [hK])
  obtain ⟨N,hN⟩ := exists_nat_gt (2*d)
  refine ⟨K,d,p,max t₁ t₂,N,hK,by linarith only [hK,hd],hp,ht₁.trans (le_max_left _ _),
    Nat.cast_pos.mp (show (0:ℝ) < N by linarith only [hK,hd,hN]),hN,?_⟩
  intro F hS hv hk ht
  constructor
  · intro j i
    unfold Window.success Window.region Window.W
    rw [hS,hv,hk]
    exact htest F.t ((le_max_right _ _).trans ht) _ _
  · refine le_trans ?_ (hbin F.t ((le_max_left _ _).trans ht) F.u F.m F.boxes)
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hω
    change ¬ F.usable (D.read ω) at hω
    unfold Window.usable Window.W Window.b at hω
    rw [hS,hv,hk] at hω
    simp only [not_forall] at hω
    obtain ⟨q,hq,hj,hi,hc,hn⟩ := hω
    exact ⟨q,hq,hj,hi,hc,hn⟩

end Basis

end

section

universe u

namespace Window

variable {Ω : Type u} [MeasurableSpace Ω] (D : Basis Ω)
  {F : Window} {f : Price} {floor : Option ℝ} {i : ℕ × ℤ} {j : ℤ}
  {E V Y : Set AxisZ} {p d t₀ : ℝ} {N : ℕ}

/-- Only the ordinary control and the panel estimate enter the bad event. -/
def bad (D : Basis Ω) (F : Window) (f : Price) : Set Ω :=
  {ω | ¬ F.controlled f (D.read ω)} ∪ {ω | ¬ F.usable (D.read ω)}

lemma bad_le (hr : Rare D F) {δ : ℝ}
    (hc : D.law.real {ω | ∃ q, Qualified (slab F.a F.T (D.read ω)) f (F.S.B F.s) q ∧
        ¬ Portions F.S F.v F.s F.L q} ≤ δ) :
    D.law.real (bad D F f) ≤ δ + (F.boxes.card:ℝ) * Real.exp (-(F.m:ℝ)) := by
  refine (measureReal_union_le _ _).trans (add_le_add (le_trans ?_ hc) hr)
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω h
  change ¬ F.controlled f (D.read ω) at h
  obtain ⟨q,hq⟩ := not_forall.mp h
  exact ⟨q,not_imp.mp hq⟩

lemma good {ω : Ω} (h : ω ∉ bad D F f) :
    F.controlled f (D.read ω) ∧ F.usable (D.read ω) :=
  ⟨of_not_not (fun hn => h (.inl hn)),of_not_not (fun hn => h (.inr hn))⟩

end Window

end

end TetrominoDeposition.Sh.Upright.Priced.Core
