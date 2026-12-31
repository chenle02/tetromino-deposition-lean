/-
Le Chen. T:sh-order, I10d. P:sh-bar-count III.2. Book, Chapter 20. One event for both
faces and all prescribed pairs.
-/
module

public import TetrominoDeposition.Sh.UprightTiltedProofRestriction

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.TiltedPanel

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)

open Slab
open Diameter (Visible)
open Shells.Costs (layer_mono)

universe u

/-- Universal quantification over the two ordinary faces of one deterministic time. -/
lemma both_faces (a : ℝ) {F : Layer → AxisZ → Prop}
    (h : ∀ c, Visible id (F c)) :
    Visible id (fun X => ∀ c, IsLayer none c → time c = a → F c X) := by
  refine ((h (before a)).and (h (after a))).congr fun X _ => ⟨?_,?_⟩
  · rintro ⟨hl,hr⟩ c hc ht
    rcases hc with hc | hc | hc
    · rw [hc,ht]; exact hl
    · rw [hc,ht]; exact hr
    · exact (hc.1 rfl).elim
  · exact fun hf => ⟨hf _ (.inl rfl) rfl,hf _ (.inr (.inl rfl)) rfl⟩

/-- Specify the pairs of sites to test, the lower bound on all histories,
and an optional upper bound to be attained by at least one history. -/
structure Window where
  sites : ℤ → ℤ → Prop
  low : ℤ → ℤ → ℝ
  need : Prop
  high : ℤ → ℤ → ℝ

namespace Window

variable (J : Window) (v a T : ℝ)

def fits (X : AxisZ) : Prop :=
  ∀ c, IsLayer none c → time c = a → ∀ d, IsLayer none d → time d = a+T →
    ∀ i j, J.sites i j →
      (∀ p, Endpoints X none c d i j p → J.low i j ≤ cost v p) ∧
      (J.need → Reach X v c d i j (J.high i j))

lemma visible : Visible id (J.fits v a T) := by
  unfold fits
  apply both_faces
  intro c
  apply both_faces
  intro d
  apply Visible.all
  intro i
  apply Visible.all
  intro j
  apply (Visible.const _).imp
  have low := (cost_visible (c := c) (d := d) i j v (R := Iio (J.low i j))
    measurableSet_Iio).neg
  have high := cost_visible (c := c) (d := d) i j v (R := Iic (J.high i j))
    measurableSet_Iic
  refine (low.and ((Visible.const J.need).imp high)).congr fun X _ =>
    and_congr ?_ (imp_congr_right fun _ => ?_)
  · constructor
    · intro h p hp
      exact le_of_not_gt fun hlt => h ⟨p,hp,hlt⟩
    · rintro h ⟨p,hp,hlt⟩
      exact not_lt.mpr (h p hp) hlt
  · constructor
    · rintro ⟨p,⟨hp,hi,hj⟩,h⟩; exact ⟨p,hp,hi,hj,h⟩
    · rintro ⟨p,hp,hi,hj,h⟩; exact ⟨p,⟨hp,hi,hj⟩,h⟩

lemma persist {X Y : AxisZ}
    (h : ∀ t ∈ Icc a (a+T), ∀ z, Launch X t z ↔ Launch Y t z)
    (hf : J.fits v a T X) : J.fits v a T Y := by
  intro c hc h₁ d hd h₂ i j hij
  have hin : ∀ t : ℝ, c ≤ before t → after t ≤ d → t ∈ Icc a (a+T) :=
    fun t hs ht => ⟨h₁.ge.trans (layer_mono hs),(layer_mono ht).trans h₂.le⟩
  obtain ⟨hl,hu⟩ := hf c hc h₁ d hd h₂ i j hij
  constructor
  · rintro p ⟨hp,h₃⟩
    exact hl p ⟨Diameter.splice_persist hp fun t hs ht _ => (h t (hin t hs ht) _).symm,h₃⟩
  · intro hneed
    obtain ⟨p,hp,hs⟩ := hu hneed
    exact ⟨p,Diameter.splice_persist hp fun t hs ht _ => h t (hin t hs ht) _,hs⟩

/-- Transfer a bound under one product law to the original records under all clock laws.
Only launches in the closed window enter the tests, including for e = 0. -/
theorem slab {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hn : Clocks P N) (e : Time) {err : ℝ} {ok : Counts → Prop}
    (hprob : (P.prod P).real {w | ¬ J.fits v (-((e:ℝ)+T)) T (two N w)} ≤ err)
    (hgood : ∀ n, good n → J.fits v (-((e:ℝ)+T)) T (Anchor.axis n) → ok n) :
    SlabBound.{u} e T err ok := by
  let b := -((e:ℝ)+T)
  obtain ⟨A,hA,hfit⟩ := J.visible v b T
  have hl : (strip e T).Local (fun X => X ∈ A) := by
    intro X Y hX hY h
    apply propext
    change X ∈ A ↔ Y ∈ A
    rw [hfit X hX,hfit Y hY]
    exact ⟨J.persist v b T (fun t ht z => h t ht z (mem_univ _)),
      J.persist v b T (fun t ht z => (h t ht z (mem_univ _)).symm)⟩
  refine ⟨Anchor.axis ⁻¹' A,Anchor.axis_meas hA,?_,?_,?_⟩
  · intro n m hr hr' he
    exact local_clocks (e := e) (T := T) hl hr hr' he
  · intro Θ _ Q _ N' hn'
    rw [show Q.real {ω | N' ω ∉ Anchor.axis ⁻¹' A} = P.real {ω | Anchor.axis (N ω) ∉ A}
      from clock_failure hn hn' hA]
    refine (restrict_failure (e := e) (T := T) hn hA hl).trans ?_
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) hprob
    filter_upwards [(model hn).regular] with w hw hbad hok
    exact hbad ((hfit _ hw).mpr hok)
  · intro n hg ha
    exact hgood n hg ((hfit _ (Anchor.axis_regular hg.1)).mp ha)

end Window

end TetrominoDeposition.Sh.Upright.TiltedPanel
