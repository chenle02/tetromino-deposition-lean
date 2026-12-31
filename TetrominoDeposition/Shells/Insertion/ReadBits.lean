/-
Le Chen. S6 insertion. Rational time probes detect precisely inclusion of marked points. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.ReadCode

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)
open Graphical (Time)

open Graphical (test_const test_exists)

abbrev Probe := ℚ × ℚ × Tag

def Probe.valid (p : Probe) (b : Band) : Prop :=
  (0:ℝ) < p.1 ∧ (p.1:ℝ) < p.2.1 ∧ (p.2.1:ℝ) < b.span ∧ p.2.2.1 ∈ b.sites

def bits (b : Band) (x : Code) (p : Probe) : Bool := by
  classical
  exact if p.valid b ∧ ∃ i < x.1,
    (x.2 i).1 ∈ Ioc (p.1:ℝ) (p.2.1:ℝ) ∧ (x.2 i).2 = p.2.2 then true else false

lemma bits_meas (b : Band) : Measurable (bits b) := by
  classical
  refine Measurable.of_eval fun p => ?_
  unfold bits
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (test_const (p.valid b)).inter (test_exists fun i =>
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_Ioc.preimage (read_point_meas i).fst).inter
        (measurableSet_eq_fun (read_point_meas i).snd measurable_const)))

lemma probe_yes (p : Prop) [Decidable p] : (if p then true else false) = true ↔ p := by
  split <;> simp_all

lemma bits_true (b : Band) (x : Code) (p : Probe) :
    bits b x p = true ↔ p.valid b ∧ ∃ t ∈ Ioc (p.1:ℝ) (p.2.1:ℝ), Holds x t p.2.2 := by
  classical
  rw [bits,probe_yes]
  constructor
  · rintro ⟨hv,i,hi,ht,hz⟩
    exact ⟨hv,_,ht,i,hi,Prod.ext rfl hz⟩
  · rintro ⟨hv,t,ht,i,hi,he⟩
    exact ⟨hv,i,hi,by rw [he]; exact ht,congrArg Prod.snd he⟩

lemma proper_holds {b : Band} {x : Code} {t : ℝ} {z : Tag} (hx : Proper b x)
    (h : Holds x t z) : t ∈ Ioo 0 b.span ∧ z.1 ∈ b.sites := by
  obtain ⟨i,hi,he⟩ := h
  have hh := hx.1 i hi
  rw [he] at hh
  exact hh

private lemma read_isolate {b : Band} {t : ℝ} {z : Tag} (ht : t ∈ Ioo 0 b.span)
    {y : Code} (h : ¬ Holds y t z) :
    ∃ l r : ℚ, (0:ℝ) < l ∧ (r:ℝ) < b.span ∧ t ∈ Ioc (l:ℝ) (r:ℝ) ∧
      ∀ s ∈ Ioc (l:ℝ) (r:ℝ), ¬ Holds y s z := by
  have hf : {s | Holds y s z}.Finite := by
    refine ((Set.finite_Iio y.1).image fun i => (y.2 i).1).subset ?_
    rintro _ ⟨i,hi,he⟩
    exact ⟨i,hi,congrArg Prod.fst he⟩
  obtain ⟨a,c,ha,hc⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hf.isClosed.isOpen_compl.mem_nhds h)
  obtain ⟨l,hl,hl'⟩ := exists_rat_btwn (max_lt ht.1 ha.1)
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (lt_min ht.2 ha.2)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hl
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp hr'
  exact ⟨l,r,h₁,h₃,⟨hl',hr.le⟩,fun _ hs => hc ⟨h₂.trans hs.1,hs.2.trans_lt h₄⟩⟩

lemma bits_le {b : Band} {x y : Code} (hx : Proper b x) (_hy : Proper b y) :
    bits b x ≤ bits b y ↔ Extends x y := by
  constructor
  · intro h t z ht
    by_contra hn
    obtain ⟨hb,hz⟩ := proper_holds hx ht
    obtain ⟨l,r,hl,hr,hm,ha⟩ := read_isolate hb hn
    let p : Probe := (l,r,z)
    have hf : bits b x p = true :=
      (bits_true b x p).mpr ⟨⟨hl,hm.1.trans_le hm.2,hr,hz⟩,t,hm,ht⟩
    obtain ⟨_,s,hs,hh⟩ := (bits_true b y p).mp
      (le_antisymm (by simp) (hf.symm.trans_le (h p)))
    exact ha s hs hh
  · intro h p
    cases he : bits b x p
    · simp
    obtain ⟨hv,t,ht,hu⟩ := (bits_true b x p).mp he
    exact ((bits_true b y p).mpr ⟨hv,t,ht,h t _ hu⟩).symm.le

end TetrominoDeposition.Shells.Insertion
