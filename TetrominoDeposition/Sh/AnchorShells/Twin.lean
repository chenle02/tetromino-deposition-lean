/-
Le Chen. Square IV.2. The same translation for the original and fresh systems. No two launches
tie and the translated test faces are quiet almost surely. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorShells.Silent
public import TetrominoDeposition.Sh.AnchorShells.Splice

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Classical ENNReal

namespace TetrominoDeposition.Sh.AnchorShell

open Graphical Shells Shells.Selected Exchange
open Shells.Variables (Band Clear)
open Cell (AxisZ Copies Tag)
open Refill (Box)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {s t : ℝ} {y : ℤ} {X Y : AxisZ}

lemma separate_launch (h : Safe X Y) {i k : Tag} (hi : Launch X t i) :
    ¬ Launch Y t k := by
  intro hk
  by_cases ht : 0 < t
  · simp only [Launch,ite_eq_left ht] at hi hk
    exact h.1.2.2 (|t|).toNNReal i k hi hk
  · simp only [Launch,ite_eq_right ht] at hi hk
    exact h.2.2.2 (|t|).toNNReal i k hi hk

lemma safe_of_launch (hx : RegularAxis X) (hy : RegularAxis Y)
    (hf : ∀ t i k, Launch X t i → ¬Launch Y t k) : Safe X Y := by
  have halves {Z : AxisZ} (h : RegularAxis Z) : GoodHalf Z.1 ∧ GoodHalf Z.2 := by
    obtain ⟨n,m,b,c,hn,hm,rfl⟩ := h
    exact ⟨⟨n,b,hn,rfl⟩,⟨m,c,hm,rfl⟩⟩
  obtain ⟨hx₁,hx₂⟩ := halves hx
  obtain ⟨hy₁,hy₂⟩ := halves hy
  refine ⟨⟨hx₁,hy₁,?_⟩,⟨hx₂,hy₂,?_⟩⟩
  · intro u i k hi hk
    have ht : 0 < (u:ℝ) := hi.1
    have hh := hf (u:ℝ) i k
    simp only [Launch,ite_eq_left ht,abs_of_pos ht,Real.toNNReal_coe] at hh
    exact hh hi hk
  · intro u i k hi hk
    have ht : ¬0 < -(u:ℝ) := not_lt.mpr (neg_nonpos.mpr u.2)
    have hh := hf (-(u:ℝ)) i k
    simp only [Launch,ite_eq_right ht,abs_neg,abs_of_nonneg (show 0 ≤ (u:ℝ) from u.2),
      Real.toNNReal_coe] at hh
    exact hh hi hk

lemma scan_safe (h : Safe X Y) (hX : SeenFrom s y (scan s y X) X)
    (hY : SeenFrom s y (scan s y Y) Y) : Safe (scan s y X) (scan s y Y) := by
  apply safe_of_launch (scan_regular _ _ h.left) (scan_regular _ _ h.right)
  rintro t ⟨i,e⟩ ⟨k,b⟩ hi hk
  exact separate_launch h ((hX t i e).mpr hi) ((hY t k b).mpr hk)

lemma fill_clear (h : Safe X Y) (hx : ∀ I, Clear I X) (hy : ∀ I, Clear I Y)
    {a b : ℝ} (hab : a ≤ b) (F : Set ℤ) : ∀ I, Clear I (fillBox a b F X Y) := by
  have h0 (t : ℝ) (z : Tag) (hu : ¬ Launch X t z) (hv : ¬ Launch Y t z) :
      ¬ Launch (fillBox a b F X Y) t z := by
    rw [fill_launch hab F h]
    split <;> assumption
  exact fun I z => ⟨h0 _ _ (hx I z).1 (hy I z).1,h0 _ _ (hx I z).2 (hy I z).2⟩

/-- A pair of original samples and a pair of auxiliary samples. Each
sample is the negative half of its own system. -/
def twin (N : Ω → Counts) (s : ℝ) (y : ℤ) (w : (Ω × Ω) × (Ω × Ω)) : Copies :=
  (scan s y (extend N (w.1.1,w.2.1)),scan s y (extend N (w.1.2,w.2.2)))

lemma twin_mp (h : Clocks P N) (s : ℝ) (y : ℤ) :
    MeasurePreserving (twin N s y) ((P.prod P).prod (P.prod P))
      ((axisLaw P N).prod (axisLaw P N)) := by
  have hv := (scan_mp h s y).comp (extend_mp h)
  exact (hv.prod hv).comp (Cell.pair_rows P)

lemma twin_ae (h : Clocks P N) (s : ℝ) (y : ℤ) :
    ∀ᵐ w ∂(P.prod P).prod (P.prod P),
      let u := twin N s y w
      Safe u.1 u.2 ∧ (∀ I, Clear I u.1) ∧ (∀ I, Clear I u.2) ∧
        View s y u.1 (N w.1.1) ∧ View s y u.2 (N w.1.2) := by
  have hq := silent_ae h s
  have hs := safe_pair_ae (marked h)
  have hm := (Cell.pair_rows P).quasiMeasurePreserving
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs,
    Measure.quasiMeasurePreserving_snd.ae hs,hm.ae (Measure.quasiMeasurePreserving_fst.ae hq),
    hm.ae (Measure.quasiMeasurePreserving_snd.ae hq)] with w h1 h2 q1 q2
  have he : Safe (extend N (w.1.1,w.2.1)) (extend N (w.1.2,w.2.2)) := ⟨h2,h1⟩
  obtain ⟨v1,c1⟩ := scan_clear he.left q1 y
  obtain ⟨v2,c2⟩ := scan_clear he.right q2 y
  exact ⟨scan_safe he v1 v2,c1,c2,view_of_seen (w := (w.1.1,w.2.1)) (N := N) v1,
    view_of_seen (w := (w.1.2,w.2.2)) (N := N) v2⟩

end TetrominoDeposition.Sh.AnchorShell
