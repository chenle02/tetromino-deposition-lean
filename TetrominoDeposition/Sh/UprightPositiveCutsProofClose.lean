/-
Le Chen. T:sh-order, I13 R1. L:sh-i13. Use the ordinary diameter on the same class as the
option run. The witness pair remains fixed as the radius and option vary. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPositiveCutsProofCompetitor

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Refill.First

open Graphical (Time Counts Clocks good)
open Shells Cuts
open Shells.Variables (Scales radius)
open Exchange (Cut cuts bulk sixOptions)
open Anchor (pre post)
universe u v
variable {d : Data} {m : Counts} {o : Cut} {s : Exchange.System} {J : Bool}
  {opt : ZeroOption} {p : History} {c : ℝ} {K R B D L : ℝ}

def Close (d : Data) (m : Counts) (B D : ℝ) : Prop :=
  ∀ J : Bool, ∀ p q, contender m (pre d.H) (pre 0)
    (Free (group d J).site (group d J).offer) B p →
    contender m (pre d.H) (pre 0) (Free (group d J).site (group d J).offer) B q →
    ∀ t : Time, t ≤ d.H → |(p.site (pre t) : ℝ) - q.site (pre t)| ≤ D

lemma widen {t : ℝ} (ht : t ≤ L) {q : History}
    (hq : (d.atCut m o).Through J t q) : (d.atCut m o).Through J L q := by
  obtain ⟨⟨hp,a,M,hf,hm,hb⟩,hr⟩ := hq
  exact ⟨⟨hp,a,M,hf,hm,hb.trans ht⟩,hr⟩

lemma option_bounds (paths : UprightPaths.{u}) (hs : Windows.Admissible (system d m o))
    (hd : (d.atCut m o).Bounds K R) (hg : 5*R+5 ≤ L) (hl : 6*L ≤ B)
    (hclose : Close d m B D) {w : History} (hw : (d.atCut m o).Through J L w)
    (hp : (system d m o).Runs opt J p c) :
    c + pay p ≤ Windows.best (system d m o) J + L ∧
    (Windows.best (system d m o) J - 5*L ≤ c + pay p → AtCut opt p (D+3)) := by
  obtain ⟨q,a,hq,hx,hf,ha⟩ := competitor paths hs hd hp
  have hq' : a ∈ totals m (pre d.H) (pre 0) ((d.atCut m o).offers J) := ⟨q,hq,hf⟩
  have hR := hd.2.1
  refine ⟨by linarith [physical_le paths hs hq'],?_⟩
  intro hb
  have hww := (widen (by linarith : L ≤ B) hw).1
  obtain ⟨_,_,M,_,hm,_⟩ := hw.1
  have hu := physical_le paths hs (J := J) (show M ∈ totals m (pre d.H) (pre 0)
    ((d.atCut m o).offers J) from hm.1)
  have hqq : contender m (pre d.H) (pre 0) ((d.atCut m o).offers J) B q :=
    ⟨hq,a,M,hf,hm,by linarith⟩
  have ht := (Windows.clock_times hs).2.1
  rw [show (system d m o).hor.toNNReal = d.H from Real.toNNReal_coe] at ht
  change contender m (pre d.H) (pre 0) ((d.atCut m o).offers J) B w at hww
  rw [offers] at hww hqq
  have hc := hclose J q w hqq hww (d.atCut m o).r ht
  rw [hx,hw.2.1,Int.cast_add] at hc
  have hi : |(p.site (before 0) : ℝ)| ≤ D+1 := by
    cases J
    · change |(p.site (before 0) : ℝ) + o.2 - ((o.2 + 1 : ℤ) : ℝ)| ≤ D at hc
      push_cast at hc
      rw [abs_le] at hc ⊢
      constructor <;> linarith
    · change |(p.site (before 0) : ℝ) + o.2 - o.2| ≤ D at hc
      rw [add_sub_cancel_right] at hc
      exact hc.trans (by linarith)
  intro t hon ht
  have hh := (instant_bound hp.1.1 (cut_faces hs hp).1 hon ht).1
  rw [abs_le] at hi hh ⊢
  constructor <;> linarith

lemma small_of_close {S : Scales} {b ρ ε : ℝ} (paths : UprightPaths.{u})
    (hw : Supported d m K b) (hq : (d.atCut m o).Quiet) (hp : (d.atCut m o).Positive)
    (hg : 5*cap b d.n+5 ≤ L) (hl : 6*L ≤ B) (hclose : Close d m B D)
    (hscale : ∀ j ∈ scales ρ d.n,
      L ≤ ε*S.B (radius j) ∧ D+3 ≤ ε*S.W (radius j)) :
    Small S ρ L ε d m o := by
  obtain ⟨hd,_,_,_,_,⟨f,q,hf,hq',ha⟩,_⟩ := hw.at_cut o ⟨hq,hp⟩
  have hs := admissible hq
  let w := fun J : Bool => if J then f else q
  have ht (J : Bool) : (d.atCut m o).Through J L (w J) := by
    cases J
    · exact widen hg hq'
    · exact widen hg hf
  refine ⟨hs,w,⟨ht true,ht false,ha⟩,?_⟩
  intro j hj
  obtain ⟨h₁,h₂⟩ := hscale j hj
  refine ⟨h₁,?_⟩
  intro opt _ J p c hr
  obtain ⟨hup,hlo⟩ := option_bounds paths hs hd hg hl hclose (ht J) hr
  exact ⟨hup.trans (add_le_add le_rfl h₁),fun h t h₃ h₄ => (hlo h t h₃ h₄).trans h₂⟩

end TetrominoDeposition.Sh.Upright.Refill.First
