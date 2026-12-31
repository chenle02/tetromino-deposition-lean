/-
Le Chen. T:sh-order, I11b, P:sh-bar-count A2. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightFree.Crossing
public import TetrominoDeposition.Sh.UprightFree.Search
public import TetrominoDeposition.Sh.UprightFree.Bridge
public import TetrominoDeposition.Sh.UprightFree.Numbers

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.A2

open Graphical Shells Shells.Variables

open Cell (elapsed)
universe u

/-- The exact single-site upper test in I9a. -/
def High (S : Scales) (v : ℝ) (T : Time) (x : ℤ) (r : ℝ) (n : Counts) : Prop :=
  ∃ d : Time, d ≤ T ∧ ∃ (y : ℤ) (q : ℝ), best (3/4) n full d T y x = ↑q ∧
    r * S.B T < q - ((T:ℝ) - d)*v + |(y:ℝ)-x|/(2*S.B T)

lemma scale_le {S : Scales} {g : ℝ → ℝ} (h : S.Physical g)
    {s : ℝ} (hs : S.t₀ ≤ s) : S.B (2*s) ≤ 2*S.B s := by
  have hs' := zero_lt_one.trans_le (h.t₀_ge.trans hs)
  have h₁ := (h.ratios s (2*s) hs (by linarith)).2.2
  rw [mul_div_cancel_right₀ _ hs'.ne'] at h₁
  exact (div_le_iff₀ (h.pos s hs')).mp
    (h₁.trans (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]))

lemma hit_high (hp : UprightPaths.{u}) {S : Scales} {g : ℝ → ℝ} (h : S.Physical g)
    {s : ℝ} (hs : S.t₀ ≤ s) {e T : Time} (hT : (T:ℝ) = 2*s)
    {z i j : ℤ} {b L : ℝ} {l : Grid e s} {n : Counts}
    (hn : good n) (hq : ∀ r : Grid e s, ∀ x, ¬ring n x (clock r))
    (hb : 1 ≤ (b-L)/2 + (|(i:ℝ)-j|-1)/8)
    (hc : Found S (g 0) s z i j (b*S.B s) l n)
    (hB : Return S (g 0) L s z i (elapsed (clock l) n)) :
    High S (g 0) T (Free.anchor S s z i) ((b-L)/2 + (|(i:ℝ)-j|-1)/8) (elapsed e n) := by
  have hs' := zero_lt_one.trans_le (h.t₀_ge.trans hs)
  obtain ⟨r,hlr,p,ha,hi,hj,hv⟩ := hc
  rw [← clock_pre l,← clock_post r] at ha
  have hd := clock_anti hlr.le
  obtain ⟨hu,h₁,h₂⟩ := clock_remaining hT hs' l
  obtain ⟨cs,q,hq',hqv⟩ := cross hp hn hd hu (hq r) ha hv (hB _ h₁ h₂ _ hi)
  obtain ⟨w,hw,hqw⟩ := to_best hn (clock_mem r).1 (hd.trans hu) hq'
  refine ⟨clock r-e,tsub_le_iff_left.mpr (hd.trans hu),p.finish,w,hw,?_⟩
  have he : ((e+T:Time):ℝ) - clock r = (T:ℝ) - ((clock r-e:Time):ℝ) := by
    rw [NNReal.coe_add,NNReal.coe_sub (clock_mem r).1]
    ring
  rw [he] at hqv
  have ht := penalty (h.pos s hs') (h.pos T (by rw [hT]; positivity))
    (hT.symm ▸ scale_le h hs) (abs_nonneg _) (far (i := i) hj) (abs_nonneg _) hb
  exact ht.trans_lt (by linarith only [hqw,hqv])

lemma hit_bound (hp : UprightPaths.{u}) {S : Scales} {g : ℝ → ℝ} (h : S.Physical g)
    {s : ℝ} (hs : S.t₀ ≤ s) {e T : Time} (hT : (T:ℝ) = 2*s)
    {z i j : ℤ} {b L : ℝ} (hb : 1 ≤ (b-L)/2 + (|(i:ℝ)-j|-1)/8)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hn : Clocks P N)
    {F : Set Counts} (hf : MeasurableSet F)
    (hg : ∀ n, good n → n ∈ F → Return S (g 0) L s z i n)
    (hhalf : ∀ l : Grid e s, 1/2 ≤ P.real ((elapsed (clock l) ∘ N) ⁻¹' F)) :
    P.real {ω | SomeHit S (g 0) e s z i j (b*S.B s) (N ω)} ≤
      2 * P.real {ω | High S (g 0) T (Free.anchor S s z i)
        ((b-L)/2 + (|(i:ℝ)-j|-1)/8) (elapsed e (N ω))} := by
  have quiet : ∀ᵐ ω ∂P, ∀ r : Grid e s, ∀ x, ¬ring (N ω) x (clock r) :=
    ae_all_iff.mpr fun r => ae_all_iff.mpr fun x => Cell.quiet_at hn x _
  have hh := search (S := S) (v := g 0) (z := z) (i := i) (j := j) (b := b*S.B s)
    (A := {ω | High S (g 0) T (Free.anchor S s z i)
        ((b-L)/2 + (|(i:ℝ)-j|-1)/8) (elapsed e (N ω))})
    hn (fun _ => F) (fun _ => hf) hhalf (by
      intro l
      filter_upwards [quiet,(hp.search.2 Ω P N hn).1] with ω hq hw hc hF
      exact hit_high hp h hs hT hw.1 hq hb hc (hg _ (Cell.elapsed_good hw.1 _) hF))
  simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofNat] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)) hh

end TetrominoDeposition.Sh.Upright.A2
