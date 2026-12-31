/-
Le Chen. The two branches of the colouring and independence within a colour. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.EarlyUpper.Colouring
public import TetrominoDeposition.Ring.EarlyUpper.Windows
public import TetrominoDeposition.Ring.EarlyUpper.Independence

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Ring.EarlyUpper

open Graphical Lift Confined

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- One colour per site. -/
def single (L : ℕ) [NeZero L] (x : ZMod L) : Fin L := ⟨x.val, ZMod.val_lt x⟩

/-- With one colour per site every colour class has at most one site, so any
family is independent within a colour. -/
lemma single_indep {L : ℕ} [NeZero L] (Z : ZMod L → Ω → ℝ) (c : Fin L) :
    iIndepFun (fun i : ↥(Finset.univ.filter (fun i => single L i = c)) => Z i.val) P := by
  have : Subsingleton ↥(Finset.univ.filter (fun i => single L i = c)) := by
    refine ⟨fun a b => Subtype.ext ?_⟩
    have ha := (Finset.mem_filter.mp a.2).2
    have hb := (Finset.mem_filter.mp b.2).2
    have hv : (a.val).val = (b.val).val := by
      have := congrArg Fin.val (ha.trans hb.symm)
      simpa [single] using this
    exact ZMod.val_injective L hv
  exact iIndepFun.of_subsingleton

/-- Variables read a.s. from the local data on windows of radius r, coloured
with m = ⌊2r⌋ + 1, are independent within each colour. -/
lemma reader_indep {N : Ω → Counts} {M : Ω → Cell.Bits} {α : unitInterval}
    (hm : MarkedClocks α P N M) {L : ℕ} [NeZero L] (s t : Time) {r : ℝ}
    (Z : ZMod L → Ω → ℝ) (g : ZMod L → (Cell.Observation → ℕ) → ℝ) (hg : ∀ i, Measurable (g i))
    (hae : ∀ i, Z i =ᵐ[P] fun ω => g i (localData (window i r) s t (rep L) (N ω) (M ω)))
    (c : Fin (2 * (⌊2*r⌋₊ + 1))) :
    iIndepFun (fun i : ↥(Finset.univ.filter
      (fun i => colour L (⌊2*r⌋₊ + 1) (Nat.add_one_pos ⌊2*r⌋₊) i = c)) => Z i.val) P := by
  have hrm : 2*r < ((⌊2*r⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one _
  have hd : Pairwise fun (i j : ↥(Finset.univ.filter
      (fun i => colour L (⌊2*r⌋₊ + 1) (Nat.add_one_pos ⌊2*r⌋₊) i = c))) =>
      Disjoint (rep L '' window i.val r) (rep L '' window j.val r) := by
    intro i j hij
    have hc : colour L (⌊2*r⌋₊ + 1) (Nat.add_one_pos ⌊2*r⌋₊) i.val =
        colour L (⌊2*r⌋₊ + 1) (Nat.add_one_pos ⌊2*r⌋₊) j.val :=
      (Finset.mem_filter.mp i.2).2.trans (Finset.mem_filter.mp j.2).2.symm
    have hne : (i.val).val ≠ (j.val).val := fun h =>
      hij (Subtype.ext (ZMod.val_injective L h))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨h1,h2⟩ := colour_far (Nat.add_one_pos ⌊2*r⌋₊) hlt hc
      exact windows_disjoint hlt h1 h2 hrm
    · obtain ⟨h1,h2⟩ := colour_far (Nat.add_one_pos ⌊2*r⌋₊) hgt hc.symm
      exact (windows_disjoint hgt h1 h2 hrm).symm
  have hi := readings_indep (L := L) (ι := ↥(Finset.univ.filter
      (fun i => colour L (⌊2*r⌋₊ + 1) (Nat.add_one_pos ⌊2*r⌋₊) i = c)))
    (J := fun i => window i.val r) (f := fun i => g i.val) hm hd s t (fun i => hg i.val)
  exact hi.congr fun i => (hae i.val).symm

/-- The far colouring has at most 4r + 2 colours. -/
lemma far_card (r : ℝ) (hr : 0 ≤ r) : ((2 * (⌊2*r⌋₊ + 1) : ℕ) : ℝ) ≤ 4*r + 2 := by
  have := Nat.floor_le (by linarith : (0:ℝ) ≤ 2*r)
  push_cast
  linarith

end TetrominoDeposition.Ring.EarlyUpper
