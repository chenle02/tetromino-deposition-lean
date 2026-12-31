/-
Le Chen. T:sh-order, I10f. No measurable reader of the full interior site records. Book,
Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightLocalProofCases
public import TetrominoDeposition.Sh.UprightLocalProofSizes
public import TetrominoDeposition.Sh.UprightLocalProofSpeed

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.LocalBox

open Graphical Shells
open Anchor (Span axis pre post)

open Shells.Variables (Scales)

universe u

/-- On a common interior event of positive probability, silence forces
loss while a large count at the first exterior site prevents it. Either
choice is independent of any decision made on the interior records. -/
lemma no_reader {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} (hn : Clocks P N)
    {e : Time} {v t h : ℝ} {a b : Layer} (ht : 0 < t) (hab : panel e 1 t a b)
    {I J : Set ℤ} {i R : ℤ} (hI : I.Finite) (hJ : J.Finite)
    (hsmall : (hJ.toFinset.card:ℝ) < v*t-h)
    (hi : i ∈ I) (hR : i ≤ R) (hout : R ∉ J) (hrow : Ico i R ⊆ J) :
    ¬ ∃ E : Set (J → Time → ℕ), MeasurableSet E ∧
      ∀ᵐ ω ∂P, siteData J (N ω) ∈ E ↔ boxLoss v h a b I univ (N ω) := by
  rintro ⟨E,hE,he⟩
  have hT : e < e + t.toNNReal := lt_add_of_pos_right _ (Real.toNNReal_pos.mpr ht)
  obtain ⟨σ⟩ := slots hT
  let U := inside σ J R
  let L := reachBox I (v*t-h) \ J
  have hL : L.Finite := (reach_finite hI _).sdiff
  have hd : Disjoint J L := Set.disjoint_left.mpr fun _ hj hl => hl.2 hj
  have hg := (regular_ae hn).and he
  have hA : 0 < P {ω | siteData J (N ω) ∈ U ∩ E} := by
    by_cases bad : 0 < P {ω | siteData J (N ω) ∈ U \ E}
    · obtain ⟨ω,⟨hr,hEω⟩,⟨hin,hout'⟩,hz⟩ := separate hn hd
        ((inside_meas σ J R).diff hE) (silent_meas (e+t.toNNReal) L) bad
        (silence hn (lt_of_le_of_lt bot_le hT) hL) hg
      exact (hout' (hEω.mpr (quiet_loss hr ht hab hJ hsmall hin hz))).elim
    have hzero := nonpos_iff_eq_zero.mp (not_lt.mp bad)
    refine (inside_pos hn σ hJ R).trans_le (measure_mono_ae ?_)
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with ω hω hu
    exact ⟨hu,Classical.byContradiction fun hx => hω ⟨hu,hx⟩⟩
  obtain ⟨B,hm,pos,hb⟩ := heavy hn σ R ⌈4*(v*t-h)/3⌉₊
  obtain ⟨ω,⟨hr,hEω⟩,⟨hin,hmem⟩,hb'⟩ := separate hn (Set.disjoint_singleton_right.mpr hout)
    ((inside_meas σ J R).inter hE) hm hA pos hg
  exact chain_wins hr ht hab hi hR hrow hin (hb _ hb') (hEω.mp hmem)

/-- No particular realization of the clocks is required in the hypotheses.
When a realization is given, the unit-time mean implies positive speed. -/
theorem loss {S : Scales} {g : ℝ → ℝ} (paths : UprightPaths.{u})
    (hs : S.Physical g) (hg : Speed.{u} g) : LossNotLocal.{u} S (g 0) := by
  intro A H D ha hh hd
  by_cases hv : 0 < g 0
  · obtain ⟨s,hs',hlarge⟩ := sizes hs hv ha hh hd
    refine ⟨s,hs',?_⟩
    intro t hst e a b hab z I J Ω _ P _ N hn
    obtain ⟨ht,hr,hwidth,hsize⟩ := hlarge t hst
    obtain ⟨hI,hJ,hcard,i,hi,R,hR,hout,hrow⟩ := room z _ _ hr hwidth
    exact no_reader hn ht hab hI hJ (hcard.trans_lt hsize) hi hR hout hrow
  · refine ⟨S.t₀,le_rfl,?_⟩
    intro t _ e a b _ z I J Ω _ P _ N hn
    exact (hv (speed_pos paths hg hn)).elim

end TetrominoDeposition.Sh.Upright.LocalBox
