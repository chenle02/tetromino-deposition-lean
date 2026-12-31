/-
Le Chen. II, Chapter 20. Square adaptation of Sh.UprightRatiosProofExcess.
-/
module

public import TetrominoDeposition.Sh.PhysicalScale.Select
public import TetrominoDeposition.Cell.Translations
public import TetrominoDeposition.Cell.PhysicalScaleDropUpper
public import TetrominoDeposition.Cell.CommonOrderTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.PhysicalScale

open Graphical
open Shells Shells.Variables
open Cell (Bits)

namespace Excess

open Cell Endgame Function Cell.PhysicalExcess Cell.PhysicalScaleRatio Gaussian
open scoped ENNReal

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}
  {v b z L D e : ℝ} {w l : Time}

def overrunTest (v b : ℝ) (l : Time) (z L D e : ℝ) : Set (Counts × Marks) :=
  {r | ∃ x y : ℤ, let q := Anchor.pairRead 1 (initialWindow l) r.1 x y
    0 ≤ q ∧ -L ≤ (q - (l:ℝ)*v)/b ∧
      |(y:ℝ)-z| ≤ D*b^2 ∧ 1 + e < ((x:ℝ)-y)/b^2}

lemma overrun_meas (v b : ℝ) (l : Time) (z L D e : ℝ) :
    MeasurableSet (overrunTest v b l z L D e) := by
  apply test_exists
  intro x
  apply test_exists
  intro y
  have hm : Measurable (fun r : Counts × Marks => Anchor.pairRead 1 (initialWindow l) r.1 x y) :=
    (Anchor.pairRead_meas 1 _ x y).comp measurable_fst
  exact (measurableSet_le measurable_const hm).inter
    ((measurableSet_le measurable_const ((hm.sub_const _).div_const _)).inter (test_const _))

lemma test_ae (hm : Clocks P N) (hb : 0 < b) :
    excessSet N v b w l z L D e =ᵐ[P]
      {ω | resumeAt w (N ω, PhysicalScale.M) ∈ overrunTest v b l z L D e} := by
  filter_upwards [search_event hm] with ω hω
  have hg := (((markedRestart.{0}).1 w).2 (N ω) hω.1 PhysicalScale.M).1
  let n := (resumeAt w (N ω, PhysicalScale.M)).1
  have hG (x y : ℤ) := ((pathMaxima 1 one_mem).2 n hg Sh.full).2 0 l bot_le y |>.2.2.1 x
  constructor
  · rintro ⟨x,y,q,hq,hy,hu,hd⟩
    obtain ⟨cs,hw⟩ := (prices_restart hω.1 w l x y q).mpr hq
    have hx : (q:ℝ) ∈ valuesAt 1 n Sh.full 0 l x y := ⟨cs,hw.move⟩
    obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp
      (mt (hG x y).1.mp (Set.ne_empty_iff_nonempty.mpr ⟨_,hx⟩))
    have hle := (((hG x y).2.1 a).mp ha.symm).2 hx
    refine ⟨x,y,?_⟩
    change 0 ≤ Anchor.pairRead 1 (initialWindow l) n x y ∧
      -L ≤ (Anchor.pairRead 1 (initialWindow l) n x y - (l:ℝ)*v)/b ∧ _
    have he := (Anchor.pair_coe (w := initialWindow l) (x := x) (y := y) (n := n) one_mem).mp ha.symm
    rw [Anchor.pairRead_eq (n := n) one_mem hg,he.2]
    exact ⟨he.1,hu.trans (div_le_div_of_nonneg_right (sub_le_sub hle le_rfl) hb.le),hy,hd⟩
  · rintro ⟨x,y,hq,hu,hy,hd⟩
    simp only [Anchor.pairRead_eq one_mem hg] at hq hu
    have hx := (Anchor.pair_coe (w := initialWindow l) (x := x) (y := y) (n := n) one_mem).mpr
      ⟨hq,rfl⟩
    obtain ⟨cs,hw⟩ := (((hG x y).2.1 _).mp hx).1
    obtain ⟨q,hw,he⟩ := word.of_move (b := (resumeAt w (N ω,M)).2) hw
    rw [he] at hu
    exact ⟨x,y,q,(prices_restart hω.1 w l x y q).mp ⟨cs,hw⟩,hy,hu,hd⟩

/-- Choose the ages using just one model. Only at the end change the model
and translate the physical slab. The real centre remains arbitrary. -/
lemma transfer {S : Type*} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {A : S → Counts}
    (hm : Clocks P N) (ha : Clocks Q A) (hb : 0 < b) :
    NullMeasurableSet (excessSet N v b w l z L D e) P ∧
    P.real (excessSet N v b w l z L D e) =
      Q.real (excessSet A v b 0 l z L D e) := by
  have ht := overrun_meas v b l z L D e
  have he := test_ae (w := w) (l := l) (v := v) (z := z) (L := L) (D := D) (e := e) hm hb
  have hrec := (measurable_resumeAt w).comp (hm.1.prodMk (measurable_const (a := PhysicalScale.M)))
  refine ⟨(hrec ht).nullMeasurableSet.congr he.symm, ?_⟩
  have hid : IdentDistrib N A P Q := independent_family hm.2.2.1 ha.2.2.1 (fun _ => hm.1.eval)
    (fun _ => ha.1.eval) (fun i => site_law hm ha i i)
  have hi := hid.comp (measurable_id.prodMk (measurable_const (a := PhysicalScale.M)))
  have hr := (record_resume hm w).trans (hi.trans (record_resume ha 0).symm)
  rw [measureReal_def, measureReal_def, measure_congr he, measure_congr (test_ae ha hb)]
  exact congrArg ENNReal.toReal (hr.measure_mem_eq ht)

end

/-- The two deterministic ages work on every clock space and after
every deterministic cut. -/
theorem ages.{u} {v B : ℝ → ℝ} (data : Data.{u} v B) (hno : ¬ StrictDrop B) :
    ∀ (d₀ : ℕ) (L D e ε ρ T : ℝ),
      0 < L → 0 < D → 0 < e → 0 < ε → 0 < ρ → ρ < 1 →
      ∃ t s : Time, max 1 T ≤ (s : ℝ) ∧ (t : ℝ) = 4 ^ d₀ * (s : ℝ) ∧
        1 / 4 ^ d₀ ≤ (B (s : ℝ)) ^ 2 / (B (t : ℝ)) ^ 2 ∧
        (B (s : ℝ)) ^ 2 / (B (t : ℝ)) ^ 2 ≤ (1 + ρ) / 4 ^ d₀ ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts), Clocks P N →
          ∀ l : Time, l = t ∨ l = s → ∀ (w : Time) (z : ℝ),
            let E := excessSet N (v 0) (B (l : ℝ)) w l z L D e
            NullMeasurableSet E P ∧ P.real E ≤ ε := by
  intro d₀ L D e ε ρ T hl hd he hε hρ hρ'
  obtain ⟨S,_,Q,_,A,_,hA⟩ := bits_exist.{u} 1
  have hB := data.scale
  obtain ⟨t,s,hs,ht,hw,hw',ho⟩ := on_model hA.1 data hno
    d₀ T hl hd he hε hρ hρ'
  refine ⟨t,s,hs,ht,hw,hw',?_⟩
  intro Ω _ P _ N hm l hsel w z
  have hs₀ := zero_lt_one.trans_le ((le_max_left _ _).trans hs)
  have hpos : 0 < (l:ℝ) := by
    rcases hsel with rfl|rfl
    · rw [ht]
      positivity
    · exact hs₀
  obtain ⟨hn,heq⟩ := transfer (v := v 0) (w := w) (l := l) (z := z) (L := L)
    (D := D) (e := e) hm hA.1 (hB.1 _ hpos)
  exact ⟨hn, heq.trans_le (ho l hsel z)⟩

end Excess

end TetrominoDeposition.Sh.PhysicalScale
