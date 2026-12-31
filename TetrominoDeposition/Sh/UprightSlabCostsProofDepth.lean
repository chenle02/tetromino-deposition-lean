/-
Le Chen. T:sh-order, I10e. P:sh-bar-count III.3. Book, Chapter 20. Count from either end
of an extended window. The exponential Markov step follows Cell.Edge.Both.depth_bound.
-/
module

public import TetrominoDeposition.Sh.UprightSlabCostsProofWorld
public import TetrominoDeposition.Shells.Intervals.Extend

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Slab

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)

open Cell (EndFixed seek extent)
open PanelShift (slide carry)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {f : Ω → AxisZ}

def depth (s : EndFixed) (T : Time) (i : ℤ) (n : Counts) : ℝ :=
  extent (seek s n {0} {-1,0,1} 0 T i)

lemma depth_tail (paths : UprightPaths.{u}) (hn : Clocks P N)
    (s : EndFixed) (T : Time) (i : ℤ) (L : ℝ) :
    P.real {ω | L < depth s T i (N ω)} ≤ Real.exp (Real.exp 1 * (3 * T) - L) := by
  obtain ⟨-, -, -, -, hθ⟩ := (paths.search.2 Ω P N hn).2 s 0 T (zero_le) i
  obtain ⟨hi,hb⟩ := hθ 1
  simp only [NNReal.coe_zero,sub_zero,one_mul] at hi hb
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => (Real.exp_pos _).le)
    hi (Real.exp L)
  have h := hmk.trans hb
  rw [← le_div_iff₀' (Real.exp_pos _), ← Real.exp_sub] at h
  exact (measureReal_mono fun _ hw => Real.exp_le_exp.mpr (le_of_lt hw)).trans h

def sites (z R : ℝ) := Finset.Icc ⌊z-R⌋ ⌊z+R⌋

lemma near_site {i : ℤ} {z R : ℝ} (hi : |(i:ℝ)-z| ≤ R) : i ∈ sites z R := by
  have h₁ : z-R ≤ i := by linarith [(abs_le.mp hi).1]
  have h₂ : (i:ℝ) ≤ z+R := by linarith [(abs_le.mp hi).2]
  exact Finset.mem_Icc.mpr ⟨by simpa using Int.floor_mono h₁, Int.le_floor.mpr h₂⟩

lemma site_count (z R : ℝ) (hR : 0 ≤ R) : ((sites z R).card:ℝ) ≤ 2*R+2 := by
  have h₁ : ⌊z-R⌋ ≤ ⌊z+R⌋ := Int.floor_mono (by linarith)
  have h₂ : ((sites z R).card:ℤ) = ⌊z+R⌋+1-⌊z-R⌋ := by
    rw [sites,Int.card_Icc]
    omega
  have h₃ : ((sites z R).card:ℝ) = (⌊z+R⌋:ℝ)+1-⌊z-R⌋ := by exact_mod_cast h₂
  rw [h₃]
  linarith only [Int.floor_le (z+R), Int.lt_floor_add_one (z-R)]

lemma depth_window (paths : UprightPaths.{u}) (hn : Clocks P N) (s : EndFixed)
    {K r D y : ℝ} (hK : 1 ≤ K) (hr : 0 < r) (hD : 0 ≤ D) (hy : 0 ≤ y) (z : ℝ) :
    let T : Time := ⟨K*r+1,by positivity⟩
    let L := (3*Real.exp 1*(r+1)+1)*(K+y)
    P.real {ω | ¬ ∀ i : ℤ, |(i:ℝ)-z| ≤ D*K → depth s T i (N ω) ≤ L} ≤
      (2*D+2) * Real.exp (-y) := by
  intro T L
  let E (i : ℤ) := {ω | L < depth s T i (N ω)}
  have one (i : ℤ) : P.real (E i) ≤ Real.exp (-K-y) := by
    refine (depth_tail paths hn s T i L).trans (Real.exp_le_exp.mpr ?_)
    have h₁ := mul_le_mul_of_nonneg_left hK (Real.exp_pos 1).le
    have h₂ : 0 ≤ 3*Real.exp 1*(r+1)*y := by positivity
    change Real.exp 1 * (3 * (K*r+1)) - (3*Real.exp 1*(r+1)+1)*(K+y) ≤ _
    linarith only [h₁,h₂]
  let J := sites z (D*K)
  have card : (J.card:ℝ) ≤ (2*D+2)*Real.exp K := by
    refine (site_count z _ (by positivity)).trans ?_
    calc 2*(D*K)+2 ≤ (2*D+2)*K := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp K]) (by positivity)
  calc _ ≤ P.real (⋃ i ∈ J, E i) := by
          refine measureReal_mono ?_ (measure_ne_top _ _)
          intro ω hw
          by_contra ht
          exact hw fun i hi => le_of_not_gt fun h => ht (mem_biUnion (near_site hi) h)
    _ ≤ ∑ i ∈ J, P.real (E i) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ J, Real.exp (-K-y) := Finset.sum_le_sum fun i _ => one i
    _ = J.card * Real.exp (-K-y) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2*D+2)*Real.exp K * Real.exp (-K-y) :=
        mul_le_mul_of_nonneg_right card (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf

/-- Pad the path by stays, then read either orientation of the search.
The bound is on the actual reward, including stays at the cut. -/
lemma cover_path (paths : UprightPaths.{u}) {X : AxisZ} {n : Counts}
    (hn : good n) (hd : Cell.exactDepth n) {e H : ℝ} (hH : 0 < H)
    (hx : Aligned n X (e+H+1)) {a b : Layer} {p : History}
    (ha : e ≤ time a) (hb : time b ≤ e+H) (hp : p.Across X none a b)
    (s : EndFixed) :
    let T : Time := ⟨H+1,by positivity⟩
    let L := depth s T (s.pin p.finish p.start) n
    pay p ≤ L ∧ |(p.displacement:ℝ)| ≤ L := by
  intro T L
  let r := -(e+H+1)
  have hp' := hx.pull (by linarith : time b < e+H+1) hp
  have h₁ : Anchor.pre T ≤ slide r a := by
    apply Shells.Intervals.before_le
    change -(H+1) ≤ time a + -(e+H+1)
    linarith
  have h₂ : slide r b ≤ Anchor.pre 0 := by
    apply le_of_lt
    apply earlier
    change time b + -(e+H+1) < -((0 : Time) : ℝ)
    rw [NNReal.coe_zero]
    linarith
  have hs := Anchor.span_pre (show (0 : Time) ≤ T from zero_le)
  obtain ⟨q,hq,hstart,hend,hcost⟩ := prolong (Anchor.axis_regular hn.1)
    (HistoryJoin.slide_layer (hp.2.1 ▸ hp.1.1 : IsLayer none a))
    (HistoryJoin.slide_layer (hp.2.2 ▸ hp.1.2.1 : IsLayer none b)) hs.1 hs.2.1 h₁ h₂ hp' 0
  have hstart' : q.start = p.start := hstart
  have hend' := hend.trans (carry_finish _ _)
  have hpay : pay p ≤ pay q := by
    rw [carry_cost, cost, cost, abs_zero] at hcost
    linarith
  obtain ⟨-, -, hqr, hdisp, -⟩ := ((paths.geometry.2 n hn).2 _ _ hs).2.2 q hq
  have hseek := paths.search.1 n hn 0 T (zero_le) q hq s
  rw [hend',hstart'] at hseek hdisp
  have hlen : (q.steps.length : ℝ) ≤ L := by
    exact Nat.cast_le.mpr ((hd s {0} {-1,0,1} 0 T (zero_le) _ _).mp hseek)
  exact ⟨hpay.trans (hqr.trans hlen), le_trans (by
    unfold History.displacement
    exact_mod_cast hdisp) hlen⟩

end TetrominoDeposition.Sh.Upright.Slab
