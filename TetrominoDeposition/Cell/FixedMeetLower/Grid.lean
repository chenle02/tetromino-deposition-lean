module

public import TetrominoDeposition.Cell.FixedMeetLower.Cross
public import TetrominoDeposition.Graphical.Refinement

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Cell.MeetBound

open Graphical

abbrev Site (k : ℕ) := ↥(Finset.Icc (-(k:ℤ)) (k:ℤ))
abbrev Index (k : ℕ) := Site k × Bool × Fin k

def index {k : ℕ} (i : Index k) : Tag × ℕ := ((i.1,i.2.1),i.2.2)

lemma index_inj (k : ℕ) : Injective (@index k) := by
  rintro ⟨x,e,l⟩ ⟨y,f,r⟩ h
  simp only [index, Prod.mk.injEq] at h
  exact Prod.ext (Subtype.ext h.1.1) (Prod.ext h.1.2 (Fin.ext h.2))

def grid (s : Time) (k : ℕ) := tick 0 (mesh 0 s k)

def bin (s : Time) {k : ℕ} (i : Index k) :=
  Ioc (grid s k (index i).2) (grid s k ((index i).2+1))

def bits (s : Time) (k : ℕ) (n : Counts) (b : Bits) (i : Index k) :=
  decide (onGrid (grid s k) (fieldOf n b) (index i) ≠ 0)

variable {k : ℕ} {s : Time} {n : Counts} {b : Bits} {S : Set Point}

lemma bits_iff (hn : good n) (i : Index k) :
    bits s k n b i = true ↔ ∃ t ∈ bin s i, HasPoint n b (index i).1 t := by
  rw [bits,decide_eq_true_eq]
  let e := (index i).1.2
  have hr := ((decomposition _ hn.1 b).2 e).1
  change () ∈ occupied (fun _ : Unit => stream e n b) 0 (mesh 0 s k)
    ((index i).1.1,(index i).2) ↔ _
  rw [occupied_iff (N:=fun _ : Unit => stream e n b) (ω:=()) hr]
  exact exists_congr fun _ => and_congr_right fun _ => stream_ring hn.1 b e

lemma bin_le {i : Index k} {t : Time} (h : t ∈ bin s i) : t ≤ s := by
  have hk : (index i).2 < k := i.2.2.isLt
  exact h.2.trans (((tick_mono 0 (mesh 0 s k)) hk).trans_eq
    (tick_end bot_le (Nat.zero_le _ |>.trans_lt hk)))

lemma near {i : Index k} {u v : Time} (hu : u ∈ bin s i) (hv : v ∈ bin s i) :
    v ≤ u + mesh 0 s k := by
  apply hv.2.trans
  unfold grid
  rw [tick_succ]
  exact add_le_add_left hu.1.le _

def Fits (s : Time) (k : ℕ) (S : Set Point) :=
  (∀ p ∈ S, ∃ i : Index k, (index i).1 = p.1 ∧ p.2 ∈ bin s i) ∧
  (∀ p ∈ S, ∀ r ∈ S, p.2 < r.2 → p.2 + mesh 0 s k + mesh 0 s k < r.2)

lemma fits (hs : S.Finite) (hw : ∀ p ∈ S, p.2 ∈ Ioc 0 s) :
    ∀ᶠ k in atTop, Fits s k S := by
  apply Eventually.and
  · refine hs.eventually_all.mpr fun p hp => ?_
    filter_upwards [eventually_gt_atTop p.1.1.natAbs] with k hk
    have hh := hw p hp
    obtain ⟨i,hi,h₁,h₂⟩ := locate (r:=mesh 0 s k) (m:=k) hh.1
      (by rw [tick_end (s:=0) (t:=s) (m:=k) bot_le (by omega)]; exact hh.2)
    have hx : p.1.1 ∈ Finset.Icc (-(k:ℤ)) (k:ℤ) := Finset.mem_Icc.mpr (by omega)
    exact ⟨(⟨_,hx⟩,p.1.2,⟨i,hi⟩),rfl,h₁,h₂⟩
  · refine hs.eventually_all.mpr fun p _ => hs.eventually_all.mpr fun r _ => ?_
    by_cases h : p.2 < r.2
    · have ht : Tendsto (fun k => p.2 + mesh 0 s k + mesh 0 s k) atTop (𝓝 p.2) := by
        simpa only [add_zero] using
          ((tendsto_const_nhds (x:=p.2)).add (mesh_small 0 s)).add (mesh_small 0 s)
      exact (ht.eventually (gt_mem_nhds h)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h' => (h h').elim

end TetrominoDeposition.Cell.MeetBound
