/- Le Chen. IV.3. Square decisions pay one for every step. Adapted from this repository's
Shells/Diameter. Source modules: Supply, Bad, FiniteBound. Book, Chapters 16 and 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Cut.Lists
public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Cut.Tally
public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Cut.Compare
public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Cut.Visits
public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Cut.Observe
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
open Shells.Diameter (Layout Region ClockLaw panel slab loss)

universe u

namespace Frame

variable {Ω : Type u} [MeasurableSpace Ω] (D : Data Ω)
  {F : Frame} {f : Price} {floor : Option ℝ} {i : ℕ × ℤ} {j : ℤ}
  {E V Y : Set AxisZ} {p d t₀ : ℝ} {N : ℕ}

/-- The two uses of line estimates at panel length t.
The constants are uniform over all the frames of that length. -/
def Tests (D : Data Ω) (F : Frame) (d p : ℝ) : Prop :=
  ∀ j i, ∃ E, Reads (F.success d j i) E ∧
    (F.region d j i).Local (fun X => X ∈ E) ∧
    (F.region d j i).Increasing E ∧ p ≤ D.μ.real E

def Rare (D : Data Ω) (F : Frame) : Prop :=
  D.law.real {ω | ¬ F.usable (D.read ω)} ≤
    F.boxes.card * Real.exp (-(F.m:ℝ))

end Frame

namespace Data

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

lemma panel_supply :
    ∃ (K d p t₀ : ℝ) (N : ℕ), 1 ≤ K ∧ 1 ≤ d ∧ 0 < p ∧ D.S.t₀ ≤ t₀ ∧
      0 < N ∧ 2*d < (N:ℝ) ∧
      ∀ F : Frame, F.S = D.S → F.v = D.v → F.K = K → t₀ ≤ F.t →
        Frame.Tests D F d p ∧ Frame.Rare D F := by
  obtain ⟨K,t₁,hK,ht₁,hbin⟩ := D.bins_usable
  obtain ⟨d,p,t₂,hd,hp,ht₂,htest⟩ := D.gain (K+4) (K+5)
    (by linarith only [hK]) (by linarith only [hK])
  obtain ⟨N,hN⟩ := exists_nat_gt (2*d)
  refine ⟨K,d,p,max t₁ t₂,N,hK,by linarith only [hK,hd],hp,ht₁.trans (le_max_left _ _),
    Nat.cast_pos.mp (show (0:ℝ) < N by linarith only [hK,hd,hN]),hN,?_⟩
  intro F hS hv hk ht
  constructor
  · intro j i
    unfold Frame.success Frame.region Frame.W
    rw [hS,hv,hk]
    exact htest F.t ((le_max_right _ _).trans ht) _ _
  · refine le_trans ?_ (hbin F.t ((le_max_left _ _).trans ht) F.u F.m F.boxes)
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hω
    change ¬ F.usable (D.read ω) at hω
    unfold Frame.usable Frame.W Frame.b at hω
    rw [hS,hv,hk] at hω
    simp only [not_forall] at hω
    obtain ⟨q,hq,hj,hi,hc,hn⟩ := hω
    exact ⟨q,hq,hj,hi,hc,hn⟩

end Data

namespace Frame

variable {Ω : Type u} [MeasurableSpace Ω] (D : Data Ω)
  {F : Frame} {f : Price} {floor : Option ℝ} {i : ℕ × ℤ} {j : ℤ}
  {E V Y : Set AxisZ} {p d t₀ : ℝ} {N : ℕ}

/-- Only the ordinary control and the panel estimate enter the bad event. -/
def bad (D : Data Ω) (F : Frame) (f : Price) : Set Ω :=
  {ω | ¬ F.controlled f (D.read ω)} ∪ {ω | ¬ F.usable (D.read ω)}

lemma bad_le (hr : Rare D F) {δ : ℝ}
    (hc : D.law.real {ω | ∃ q, Contender (slab F.a F.T (D.read ω)) f (F.S.B F.s) q ∧
        ¬ RangeCost F.S F.v F.s F.L q} ≤ δ) :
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

end Frame

namespace Frame

variable {Ω : Type u} [MeasurableSpace Ω] (D : Data Ω)
  {F : Frame} {f : Price} {floor : Option ℝ} {i : ℕ × ℤ} {j : ℤ}
  {E V Y : Set AxisZ} {p d t₀ : ℝ} {N : ℕ}

def deviation (F : Frame) (N : ℕ) (t : ℝ) : ℝ :=
  N * Real.exp (-(t^2/(2*N^2*F.size)))

lemma finite_bound (hF : F.Ready) (htest : Tests D F d p)
    (hd : 2*d*F.W ≤ F.R) (hp : 0 < p) (hN : 0 < N) (hsep : 2*d < (N:ℝ))
    {n : ℕ} (l : Layout n) (r : Fin n → ℝ) (floor : Option ℝ)
    (hstart : ∀ X q y, Scores (slab F.a F.T X) (l.price r) q y →
      |(q.start:ℝ)| + F.L*F.S.W F.T ≤ (F.G-1)*F.W)
    {t : ℝ} (ht : 0 < t) :
    let b := D.law.real (bad D F (l.price r))
    D.law.real {ω | F.failure l r floor (D.read ω)} ≤
      b + (t*(10 + (F.boxes.card:ℝ)*b) +
        (F.boxes.card:ℝ)*F.tests.card*F.deviation N t)/(p*F.m/2) := by
  have hy (j : ℤ) : ∃ Y, Reads (F.leads (l.price r) floor j) Y := sees_leads
  have hv (j : ℤ) (i : ℕ × ℤ) : ∃ V, Reads (F.bridge (l.price r) floor j i) V := sees_bridge
  choose Y hY using hy
  choose V hV using hv
  choose E hE hlocal hin hprob using htest
  refine D.tally F.tests F.boxes Y V E _ _ hF.one hp ht (fun j _ => (hY j).1)
    (fun j _ i _ => (hV j i).1) (fun j _ i _ => (hE j i).1) ?_ ?_ ?_ ?_
  · exact fun j _ i hi => Ready.compare D hF hd hi (hY j) (hV j i) (hE j i)
      (hlocal j i) (hin j i) (hprob j i)
  · exact fun j _ => Ready.trial_tail D hF hN hsep j (E j) (fun i => (hE j i).1)
      (hlocal j) ht
  · filter_upwards [D.support] with ω hω hb
    obtain ⟨L,hl,hh⟩ := lead_visits hF hω.2 (good D hb).1 floor
    exact ⟨L,hl,fun j hj hy' => hh _ hj (((hY j).2 _ hω.1).mp hy')⟩
  · filter_upwards [D.support] with ω hω hb he
    obtain ⟨hc,hu⟩ := good D hb
    obtain ⟨j,hj,hn,L,hl,hm,hh⟩ :=
      fail_visits hF (D.cut _ hω.1) hu hc (hstart _) he
    exact ⟨j,hj,mt ((hY j).2 _ hω.1).mp hn,L,hl,hm,
      fun i hi => ((hV j i).2 _ hω.1).mpr (hh _ hi)⟩

end Frame

end TetrominoDeposition.Sh.Ramp.Cut
