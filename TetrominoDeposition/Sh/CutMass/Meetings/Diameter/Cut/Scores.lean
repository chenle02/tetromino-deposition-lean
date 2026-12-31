/- Le Chen. IV.3. Square decisions pay one for every step. Adapted from this repository's
Shells/Diameter. Source modules: Prices, Lists, WideProbe, Threshold. Book, Chapters 16 and
20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.CutTarget
public import TetrominoDeposition.Shells.Diameter.AtCut
public import TetrominoDeposition.Sh.Anchor.Base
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
open Shells.Diameter (Layout Region ClockLaw panel slab slab_on Avoids)

universe u

def Maximum (P : History → Prop) (f : Price) (m : WithBot ℝ) : Prop :=
  Best {s | ∃ p, Scores P f p s} m

def Attained (P : History → Prop) (f : Price) : Prop := ∃ m : ℝ, Maximum P f ↑m

def Hits {m : ℕ} (a T b : ℝ) (l : Layout m) (r : (Fin m → ℝ) × ℝ) (X : AxisZ) : Prop :=
  ∃ z : ℝ, Maximum (slab a T X) (l.price r.1) ↑z ∧ z ∈ Icc r.2 (r.2+b)

section

variable {m : ℕ} {l : Layout m} {x y : ℤ} {s : ℝ} {p : History}
  {r : Fin m → ℝ} {P : History → Prop}

lemma scores_iff : Scores P (l.price r) p s ↔
    P p ∧ ∃ i, l.admits i p.start p.finish ∧ s = r i + pay p := by
  constructor
  · rintro ⟨hp,u,hu,rfl⟩
    obtain ⟨i,hi,rfl⟩ := Layout.price_iff.mp hu
    exact ⟨hp,i,hi,rfl⟩
  · rintro ⟨hp,i,hi,rfl⟩
    exact ⟨hp,_,Layout.price_iff.mpr ⟨i,hi,rfl⟩,rfl⟩

lemma maximum_iff {f : Price} :
    Maximum P f ↑s ↔ (∃ p, Scores P f p s) ∧
      ∀ q u, Scores P f q u → u ≤ s := by
  constructor
  · rintro (⟨_,h⟩ | ⟨u,hu,h⟩)
    · exact (WithBot.coe_ne_bot h).elim
    · obtain rfl := WithBot.coe_eq_coe.mp h
      exact ⟨hu.1,fun q t hq => hu.2 ⟨q,hq⟩⟩
  · rintro ⟨hp,h⟩
    exact Or.inr ⟨s,⟨hp,fun u ⟨q,hq⟩ => h q u hq⟩,rfl⟩

lemma maximum_unique {f : Price} {u : ℝ}
    (hs : Maximum P f ↑s) (hu : Maximum P f ↑u) : s = u := by
  obtain ⟨⟨p,hp⟩,h⟩ := maximum_iff.mp hs
  obtain ⟨⟨q,hq⟩,h'⟩ := maximum_iff.mp hu
  exact le_antisymm (h' _ _ hp) (h _ _ hq)

lemma contender_at {f : Price} {b : ℝ} (hs : Maximum P f ↑s) :
    Contender P f b p ↔ ∃ u, Scores P f p u ∧ s-u ≤ b := by
  constructor
  · rintro ⟨u,t,hp,ht,hd⟩
    exact ⟨u,hp,by rwa [show s = t from maximum_unique hs (.inr ⟨_,ht,rfl⟩)]⟩
  · rintro ⟨u,hp,hu⟩
    obtain ⟨⟨p',hp'⟩,hmax⟩ := maximum_iff.mp hs
    exact ⟨u,s,hp,⟨⟨p',hp'⟩,fun _ ⟨q,hq⟩ => hmax q _ hq⟩,hu⟩

end

section

variable {Ω : Type} [MeasurableSpace Ω] {Y : Ω → AxisZ} {a T b w : ℝ}
  {m : ℕ} {l : Layout m} {r : Ω → Fin m → ℝ} {s : Ω → ℝ}

variable {c : Layer} {p : History} {X : AxisZ} {f : Price}

lemma wide_at_iff {r : Fin m → ℝ} :
    WideAt a T b w c l r X ↔
    (IsLayer none c ∧ c ∈ Icc (before a) (after (a+T))) ∧
    ∃ s : ℝ, Maximum (slab a T X) (l.price r) ↑s ∧
      ∃ p u, Scores (slab a T X) (l.price r) p u ∧ s-u ≤ b ∧
      ∃ q v, Scores (slab a T X) (l.price r) q v ∧ s-v ≤ b ∧
        w < |(p.site c : ℝ) - q.site c| := by
  constructor
  · rintro ⟨p,q,hp,hq,hc,_,hw⟩
    obtain ⟨u,s,hp,hm',hu⟩ := hp
    have hm : Maximum (slab a T X) (l.price r) ↑s := .inr ⟨s,hm',rfl⟩
    obtain ⟨v,hq,hv⟩ := (contender_at hm).mp hq
    exact ⟨(slab_on hp.1).mp hc,s,hm,p,u,hp,hu,q,v,hq,hv,hw⟩
  · rintro ⟨hc,s,hm,p,u,hp,hu,q,v,hq,hv,hw⟩
    exact ⟨p,q,(contender_at hm).mpr ⟨u,hp,hu⟩,(contender_at hm).mpr ⟨v,hq,hv⟩,
      (slab_on hp.1).mpr hc,(slab_on hq.1).mpr hc,hw⟩

end

def Clears (a T : ℝ) (f : Price) (U : Region) (floor : Option ℝ)
    (X : AxisZ) (s : ℝ) : Prop :=
  (∀ y, floor = some y → y ≤ s) ∧
  ∀ p z, Scores (slab a T X) f p z → Avoids U p → z ≤ s

/-- The piecewise linear test of the box, thresholded at one. -/
def Leads (a T : ℝ) (f : Price) (U : Region) (floor : Option ℝ)
    (b : ℝ) (X : AxisZ) : Prop :=
  ∃ p s, Scores (slab a T X) f p s ∧ Clears a T f U floor X (s-b)

/-- A prefix and suffix with one common price yield a high enough
score if the required gain can be inserted. No hypothesis of an
actual connection enters this exterior test. -/
def Bridge (a T : ℝ) (f : Price) (U : Region) (floor : Option ℝ)
    (b u t : ℝ) (I : Set ℤ) (gain : ℝ) (X : AxisZ) : Prop :=
  ∃ p q : History, p.Across X none (before a) (before u) ∧
    q.Across X none (before (u+t)) (after (a+T)) ∧
    p.finish ∈ I ∧ q.start ∈ I ∧ ∃ r, f p.start q.finish r ∧
      Clears a T f U floor X (r + pay p + gain + pay q - b)

end TetrominoDeposition.Sh.Ramp.Cut
