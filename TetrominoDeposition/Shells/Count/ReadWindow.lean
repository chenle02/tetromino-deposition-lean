/-
Le Chen. Probe a closed time window intersected with the full path. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.ReadPrice
public import TetrominoDeposition.Shells.Interior.LocalWide

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)
open Diameter (Script readHistory readSet readSet_meas readHistory_iff readHistory_valid)
open Graphical (test_exists test_forall test_const test_imp)

open Diameter (Probe probe probe_read probe_pair probe_isLayer read_site)
open Interior (time_mono)

variable {N l u : ℝ} {X : AxisZ} {i j : Script} {p q : History} {c : Layer}

lemma window_start (h : l ≤ time c) : before l ≤ c := by
  rcases h.eq_or_lt with h|h
  · exact Prod.Lex.le_iff.mpr (.inr ⟨h,Fin.zero_le _⟩)
  · exact Prod.Lex.le_iff.mpr (.inl h)

lemma window_stop (h : time c ≤ u) : c ≤ after u := by
  rcases h.eq_or_lt with h|h
  · exact Prod.Lex.le_iff.mpr (.inr ⟨h,Fin.le_last _⟩)
  · exact Prod.Lex.le_iff.mpr (.inl h)

lemma whole_on (hp : whole N X p) :
    p.On none c ↔ IsLayer none c ∧ time c ∈ Icc 0 N := by
  rw [History.On,hp.2.1,hp.2.2]
  exact and_congr_right fun _ => ⟨fun h => ⟨time_mono h.1,time_mono h.2⟩,
    fun h => ⟨window_start h.1,window_stop h.2⟩⟩

def atWindow (N l u : ℝ) (f : ℤ → ℤ → Prop) (i j : Script) : Set AxisZ :=
  {X | ∃ k : Probe,
    let c := probe (before (max 0 l)) (after N) k X
    time c ∈ Icc (max 0 l) (min N u) ∧ f ((fullPath N i X).site c) ((fullPath N j X).site c)}

lemma atWindow_meas (N l u : ℝ) (f : ℤ → ℤ → Prop) (i j : Script) :
    MeasurableSet (atWindow N l u f i j) := by
  refine test_exists fun k => ?_
  have hc := probe_read (before (max 0 l)) (after N) k
  have h := ((Set.to_countable {v : ℤ × ℤ | f v.1 v.2}).measurableSet).preimage
    ((read_site (before 0) (after N) i hc).prodMk (read_site (before 0) (after N) j hc))
  exact (measurableSet_Icc.preimage hc.1).inter h

lemma atWindow_iff (hx : RegularAxis X) (hi : X ∈ readSet (before 0) (after N) i)
    (hj : X ∈ readSet (before 0) (after N) j) (f : ℤ → ℤ → Prop) :
    X ∈ atWindow N l u f i j ↔ ∃ c, (fullPath N i X).On none c ∧
      time c ∈ Icc l u ∧ f ((fullPath N i X).site c) ((fullPath N j X).site c) := by
  have hp : whole N X (fullPath N i X) := readHistory_valid hx hi
  constructor
  · rintro ⟨k,⟨hl,hr⟩,hf⟩
    have hc := probe_isLayer (a := before (max 0 l)) (b := after N)
      (.inl rfl) (.inr (.inl rfl)) k X
    exact ⟨_,(whole_on hp).mpr ⟨hc,(max_le_iff.mp hl).1,(le_min_iff.mp hr).1⟩,
      ⟨(max_le_iff.mp hl).2,(le_min_iff.mp hr).2⟩,hf⟩
  · rintro ⟨c,hc,⟨hl,hr⟩,hf⟩
    have ht := ((whole_on hp).mp hc).2
    obtain ⟨k,_,hk,hk',he,he'⟩ := probe_pair hx hp.1 (readHistory_valid hx hj).1
      (.inl rfl) (window_start (max_le ht.1 hl)) (after N)
    refine ⟨k,⟨time_mono hk,(time_mono hk').trans (le_min ht.2 hr)⟩,?_⟩
    change f ((fullPath N i X).site _) ((readHistory (before 0) (after N) j X).site _)
    rw [he,he']
    exact hf

end TetrominoDeposition.Shells.Count
