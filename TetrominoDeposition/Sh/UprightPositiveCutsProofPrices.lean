/-
Le Chen. T:sh-order, I13 R1. L:sh-i13. Ordinary prices read in the frame of the cut. A
repeated site retains every ticket from its original list. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPositiveCutsProofAdmissible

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
  {opt : ZeroOption} {p : History} {c : ℝ}

open Exchange.Windows (idle_iff place place_start)

def shifted (d : Data) (o : Cut) (J : Bool) (k : Fin (group d J).size) : ℤ :=
  (group d J).site k - o.2

lemma ticket {x : ℤ} : Windows.offer (system d m o) J x c ↔
    ∃ k, (group d J).site k = x + o.2 ∧ c = (group d J).offer k := by
  cases J
  · change (x + o.2 = d.list.j ∧ c = 0) ↔ ∃ _ : Fin 1, d.list.j = x + o.2 ∧ c = 0
    exact ⟨fun h => ⟨0,h.1.symm,h.2⟩,fun ⟨_,h,h'⟩ => ⟨h.symm,h'⟩⟩
  · rfl

lemma runs : s.Runs opt J p c ↔
    p.Across s.axis opt (before (-s.cut.1)) (before s.rest) ∧ Windows.offer s J p.start c := by
  cases J <;> rfl

lemma shifted_score {a : ℝ} :
    scored (Free (shifted d o J) (group d J).offer) p a ↔
    ∃ u, Windows.offer (system d m o) J p.start u ∧ a = u + pay p := by
  change scored (Free ({ group d J with site := shifted d o J } : Ordered.Offers).site
    ({ group d J with site := shifted d o J } : Ordered.Offers).offer) p a ↔ _
  rw [paid]
  constructor
  · rintro ⟨i,hi,ha⟩
    exact ⟨_,ticket.mpr ⟨i,((eq_sub_iff_add_eq).mp hi).symm,rfl⟩,ha⟩
  · rintro ⟨u,hu,ha⟩
    obtain ⟨i,hi,rfl⟩ := ticket.mp hu
    exact ⟨i,eq_sub_iff_add_eq.mpr hi.symm,ha⟩

lemma relative_best (paths : UprightPaths.{u}) (hs : Windows.Admissible (system d m o))
    (J : Bool) :
    IsGreatest {a | ∃ q : History, q.Across (system d m o).axis none (before (-o.1))
      (before (system d m o).rest) ∧ scored (Free (shifted d o J) (group d J).offer) q a}
      (Windows.best (system d m o) J) := by
  constructor
  · obtain ⟨p,c,hp,he⟩ := Windows.idle_attained paths hs J
    have h := runs.mp hp
    exact ⟨p,idle_iff.mp h.1,shifted_score.mpr ⟨c,h.2,he⟩⟩
  · rintro a ⟨p,hp,hf⟩
    obtain ⟨c,hc,rfl⟩ := (shifted_score (m := m)).mp hf
    exact Windows.idle_le paths hs (runs.mpr ⟨idle_iff.mpr hp,hc⟩)

lemma first_time (hs : Windows.Admissible (system d m o)) :
    -(system d m o).cut.1 - (system d m o).rest = -(d.H : ℝ) := by
  have h := (Windows.clock_times hs).2.2.1
  rw [show (system d m o).hor.toNNReal = d.H from Real.toNNReal_coe] at h
  exact h

lemma physical_le (paths : UprightPaths.{u}) (hs : Windows.Admissible (system d m o))
    {a : ℝ} (ha : a ∈ totals m (pre d.H) (pre 0) ((d.atCut m o).offers J)) :
    a ≤ Windows.best (system d m o) J := by
  obtain ⟨p,hp,hsc⟩ := ha
  rw [offers,paid] at hsc
  obtain ⟨k,hk,rfl⟩ := hsc
  let s := system d m o
  have h : Exchange.Windows.Seg s (-s.cut.1) s.rest (p.start-s.cut.2) (p.finish-s.cut.2)
      (place s.rest s.cut.2 p) := by
    apply Windows.seg_of_past hs le_rfl le_rfl
    rw [first_time hs,show s.rest-s.rest = -((0:Time):ℝ) by simp]
    exact ⟨hp,rfl,rfl⟩
  have hv : Windows.offer s J (place s.rest s.cut.2 p).start ((group d J).offer k) := by
    refine ticket.mpr ⟨k,?_,rfl⟩
    rw [place_start,← hk]
    exact (sub_add_cancel p.start o.2).symm
  have hh := Windows.idle_le paths hs (runs.mpr ⟨idle_iff.mpr h.1,hv⟩)
  rw [Windows.place_pay] at hh
  exact hh

end TetrominoDeposition.Sh.Upright.Refill.First
