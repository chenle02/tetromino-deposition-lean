/-
Le Chen. P:sh-chord B2. Control displacement and its mean error from the two one-sided
reaches. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Joining.Offers

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Joining

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {r T v M D C L c p σ ρ b ε η d δ A H u a : ℝ} {k : ℕ} {t : Time}

/-- The two radii have the same mean and variance bounds. -/
def radius (μ : Measure Mark) (N : Ω → Counts) (B : Ω → Marks) (r : ℝ)
    (R : Counts → Marks → Time → ℤ → ℕ) (ω : Ω) :=
  (R (N ω) (B ω) (chordTime μ r) 0 : ℝ)

structure Radius (P : Measure Ω) (r : ℝ) (R : Ω → ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ R ω
  mem : MemLp R 2 P
  mean : (∫ ω, R ω ∂P) = r
  second : (∫ ω, (R ω)^2 ∂P) ≤ 5*r^2
  fluct : (∫ ω, |R ω - r| ∂P) ≤ 2 * Real.sqrt r

lemma radius_bounds (hμ : 0 < chordClock μ) (h : Inputs μ P N B) (hr : 1 ≤ r)
    {R : Counts → Marks → Time → ℤ → ℕ} (hR : R ∈ ({chordRight,chordLeft} : Set _)) :
    Radius P r (radius μ N B r R) := by
  let Z := radius μ N B r R
  obtain ⟨hm,he,hv,_⟩ := Sh.Reach.reach_bounds hμ h (zero_lt_one.trans_le hr) 0 hR
  change MemLp Z 2 P at hm
  change (∫ ω, Z ω ∂P) = r at he
  change variance Z P ≤ 4*r at hv
  refine ⟨fun _ => Nat.cast_nonneg _,hm,he,?_,?_⟩
  · rw [variance_eq_sub hm,he] at hv
    change (∫ ω, (Z ω)^2 ∂P) - r^2 ≤ 4*r at hv
    change (∫ ω, (Z ω)^2 ∂P) ≤ 5*r^2
    nlinarith
  · rw [variance_eq_integral hm.aemeasurable,he] at hv
    have hs := variance_nonneg (fun ω => |Z ω-r|) P
    rw [variance_eq_sub (show MemLp (fun ω => |Z ω-r|) 2 P from
      (hm.sub (memLp_const r)).abs)] at hs
    change 0 ≤ (∫ ω, |Z ω-r|^2 ∂P) - (∫ ω, |Z ω-r| ∂P)^2 at hs
    simp only [sq_abs] at hs
    change (∫ ω, |Z ω-r| ∂P) ≤ 2 * Real.sqrt r
    nlinarith [Real.sq_sqrt (zero_le_one.trans hr),Real.sqrt_nonneg r]

variable {R L' U : Ω → ℝ}

lemma Radius.int (hR : Radius P r R) : Integrable R P := hR.mem.integrable (by norm_num)

lemma Radius.gap (hR : Radius P r R) : Integrable (fun ω => |R ω-r|) P :=
  (hR.int.sub (integrable_const _)).abs

lemma within {n : Counts} {b : Marks} (hn : good n) {x q : ℤ}
    (hq : passage n b 0 t x 0 = ↑q) :
    -(chordLeft n b t 0:ℝ) ≤ (x:ℝ) ∧ (x:ℝ) ≤ chordRight n b t 0 := by
  have hx : x ∈ chordReach n b t 0 := ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le hq.ge)
  rw [(chordReachLaw.{0}.1 _ hn b 0).1 t,mem_Icc,zero_sub,zero_add] at hx
  exact_mod_cast hx

lemma square (hR : Radius P r R) (hL : Radius P r L') (hm : AEStronglyMeasurable U P)
    (hb : ∀ᵐ ω ∂P, -L' ω ≤ U ω ∧ U ω ≤ R ω) :
    Integrable U P ∧ Integrable (fun ω => (U ω)^2) P ∧
      (∫ ω, (U ω)^2 ∂P) ≤ 10*r^2 := by
  have hh : ∀ᵐ ω ∂P, ‖U ω‖ ≤ R ω + L' ω := by
    filter_upwards [hb] with ω hw
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hw.1,hR.nonneg ω],by linarith [hw.2,hL.nonneg ω]⟩
  have hu := (hR.int.add hL.int).mono' hm hh
  have hv : ∀ᵐ ω ∂P, ‖(U ω)^2‖ ≤ (R ω)^2 + (L' ω)^2 := by
    filter_upwards [hb] with ω hw
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    rcases le_total 0 (U ω) with h | h
    · nlinarith [hw.2,sq_nonneg (L' ω)]
    · nlinarith [hw.1,sq_nonneg (R ω)]
  have hi := hR.mem.integrable_sq.add hL.mem.integrable_sq
  have hs := hi.mono' (hm.pow 2) hv
  refine ⟨hu,hs,(integral_mono_ae hs hi ?_).trans ?_⟩
  · exact hv.mono fun _ hw => (le_abs_self _).trans hw
  · simp only [Pi.add_apply]
    rw [integral_add hR.mem.integrable_sq hL.mem.integrable_sq]
    linarith [hR.second,hL.second]

end TetrominoDeposition.Sh.ChordEdge.Joining
