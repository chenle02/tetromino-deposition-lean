/-
Le Chen. Square V.3 Chapter 20. Use the second half of the sampled axis on negative-time
slabs. The grid construction follows Shells.Interior.BandProof.
-/
module

public import TetrominoDeposition.Sh.PanelBands.Base
public import TetrominoDeposition.Sh.AnchorLawsProof
public import TetrominoDeposition.Shells.Interior.BandProof
public import TetrominoDeposition.Shells.ClockLaw.Closure
public import TetrominoDeposition.Shells.AxisShift.Closure
public import TetrominoDeposition.Cell.CertificateClosure

@[expose] public section
noncomputable section

open MeasureTheory Set
namespace TetrominoDeposition.Sh.PanelBands

open Cell (AxisZ)
open Graphical Shells Shells.Interior

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

def sample (N : Ω → Counts) : Ω × Ω → AxisZ :=
  let f := Cell.stored N (fun _ => full)
  Prod.map f f

def law (P : Measure Ω) (N : Ω → Counts) : Measure AxisZ :=
  let Q := P.map (Cell.stored N (fun _ => full))
  Q.prod Q

lemma gridData (h : Clocks P N) : GridData (P.prod P) (sample N) (law P N) := by
  have hc := Anchor.full_marked h
  have hm := Cell.stored_meas hc
  refine ⟨⟨hm.prodMap hm,(Measure.map_prod_map P P hm hm).symm⟩,?_,grid_meas,
    fun hab n J => grid_law hc hab n J, fun hab => grid_exact hc hab⟩
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := P)).ae (regular_ae h),
    (Measure.quasiMeasurePreserving_snd (μ := P)).ae (regular_ae h)] with ω hx hy
  exact ⟨N ω.1,N ω.2,full,full,hx,hy,rfl⟩

lemma clockLaw (h : Clocks P N) : Diameter.ClockLaw (law P N) := by
  rw [← (gridData h).pres.map_eq]
  exact clockLawSupply axisShift 1 Ω P N (fun _ => full) (Anchor.full_marked h)

omit [MeasurableSpace Ω] in
lemma sample_across {w : Ω × Ω} {a b : ℝ} {p : History} (hb : b ≤ 0) :
    p.Across (sample N w) none (before a) (after b) ↔
      p.Across (Anchor.axis (N w.2)) none (before a) (after b) := by
  have he (t : ℝ) (ht : after t ≤ after b) (z : Cell.Tag) :
      Launch (sample N w) t z ↔ Launch (Anchor.axis (N w.2)) t z := by
    have h : ¬0 < t := not_lt.mpr ((Prod.Lex.monotone_fst _ _ ht).trans hb)
    simp only [Launch,ite_eq_right h]
    rfl
  exact ⟨fun hp => Diameter.splice_persist hp fun t _ ht e => he t ht _,
    fun hp => Diameter.splice_persist hp fun t _ ht e => (he t ht _).symm⟩

omit [MeasurableSpace Ω] in
lemma sample_box {w : Ω × Ω} {a b v d : ℝ} {p : History} {J : Set ℤ} (hb : b ≤ 0) :
    BoxCrossing v a b d J (sample N w) p ↔
      BoxCrossing v a b d J (Anchor.axis (N w.2)) p :=
  and_congr_left' (and_congr_left' (sample_across hb))

end TetrominoDeposition.Sh.PanelBands
