/-
Le Chen. D. One deterministic redraw. Use an integral threshold so no measurable
choice of old path, slab or centre is needed. See Sh/Contacts/WeightedDraw.lean.
-/
module

public import TetrominoDeposition.Sh.Spatial.CountGain
public import TetrominoDeposition.Sh.Spatial.CountRead
public import TetrominoDeposition.Sh.Spatial.CountSum
public import TetrominoDeposition.Sh.Contacts.DrawMenuCount

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Sh.AnchorMoment

open Graphical

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → Counts} {t r : Time}

open Cell (ClockField fieldOf clocksOf clocks_meas)
open Cell.BoxRedraw (redraw redraw_meas)
open Cell.Competition (countsOf countsOf_field countsOf_meas redraw_lintegral)
open Cell.FixedCount (budget charge)
open AnchorTest (band)
variable {W : Counts → ℤ} {h a : ℝ} {d j : ℕ} {i : ℤ}

def prize (W : Counts → ℤ) (t r : Time) (a : ℝ) (d j : ℕ) (i : ℤ) : ClockField → ℝ≥0∞ :=
  {x | |i-W (countsOf x)| ≤ (d:ℤ)}.indicator
    (fun x => (((seen t r a (countsOf x)).ncard:ℝ≥0∞) + d)^j)

lemma prize_meas (hW : Measurable W) :
    Measurable (prize W t r a d j i) := by
  have hm := (seen_size t r a).comp countsOf_meas
  have hu := hW.comp countsOf_meas
  unfold prize
  refine Measurable.indicator ?_ (hu (Set.to_countable {k | |i-k| ≤ (d:ℤ)}).measurableSet)
  exact ((measurable_of_countable (fun k : ℕ => ((k:ℝ≥0∞)+d)^j))).comp hm

omit [IsProbabilityMeasure μ] in
lemma prize_integral (hp : PathMaxima) (hs : ScoreMaxima) (hn : ∀ᵐ x ∂μ, good (N x)) :
    (∫⁻ x, prize W t r a d j i (fieldOf (N x) full) ∂μ) =
      byWinner μ N t r j a (W ∘ N) d i := by
  refine lintegral_congr_ae ?_
  filter_upwards [hn] with x hx
  simp only [prize,Set.indicator,mem_ofPred_eq,countsOf_field hx.1,seen_eq hp hs hx,
    Function.comp_apply,count]
  split <;> rfl

lemma draw_piece (hp : PathMaxima) (hs : ScoreMaxima) (hc : MarkedClocks 1 μ N (fun _ => full))
    (hn : ∀ᵐ x ∂μ, good (N x)) (hW : Measurable W)
    (t r : Time) (h a : ℝ) (d j : ℕ) (i : ℤ) (S : Set ℤ) {u v : Time} (hu : u ≤ v)
    {ε : ℝ≥0∞} (hε : ε ≠ ∞) :
    ∃ G : Set Ω, MeasurableSet G ∧
      (∀ᵐ x ∂μ, (x ∈ G → i ∈ sites (N x) t r h) ∧
        (i ∈ sites (N x) t r h → ε ≤ μ {y | paysAt W t r a d i (count (N x) t r h)
          (countsOf (redraw S u v (fieldOf (N x) full) (fieldOf (N y) full)))} → x ∈ G)) ∧
      ε * charge μ G (fun x => count (N x) t r h) 0 j ≤
        byWinner μ N t r j a (W ∘ N) d i := by
  let X := clocksOf N (fun _ => full)
  let Z (x : Ω) := ((seen t r h (N x)).ncard:ℝ≥0∞)^j
  let R (p : Ω × Ω) := redraw S u v (X p.1) (X p.2)
  let K := prize W t r a d j i
  let Y (x : Ω) := ∫⁻ y, K (R (x,y)) ∂μ
  have mX : Measurable X := clocks_meas hc
  have mZ : Measurable Z := (measurable_of_countable fun k : ℕ => (k:ℝ≥0∞)^j).comp
    ((seen_size t r h).comp hc.1.1)
  have mK : Measurable K := prize_meas hW
  have mY : Measurable (fun p => K (R p)) := mK.comp ((redraw_meas S u v).comp
    ((mX.comp measurable_fst).prodMk (mX.comp measurable_snd)))
  have mY' : Measurable Y := mY.lintegral_prod_right'
  let G := {x | i ∈ seen t r h (N x)} ∩ {x | ε * Z x ≤ Y x}
  refine ⟨G,(hc.1.1 (seen_mem t r h i)).inter (measurableSet_le (measurable_const.mul mZ) mY'),?_,?_⟩
  · filter_upwards [hn,Measure.ae_ae_of_ae_prod (Cell.Slab.redraw_real hc S hu u)] with x hx hy
    have e := seen_eq (t := t) (r := r) (h := h) hp hs hx
    refine ⟨fun hxG => e ▸ hxG.1, fun hi hprob => ⟨show i ∈ seen t r h (N x) from e.symm ▸ hi,?_⟩⟩
    change ε * Z x ≤ Y x
    rw [mul_comm]
    refine (mul_le_mul_right (hprob.trans (measure_mono_ae (t :=
      {y | Z x ≤ K (R (x,y))}) ?_)) (Z x)).trans
        (mul_meas_ge_le_lintegral (mY.comp measurable_prodMk_left) _)
    filter_upwards [hy] with y hgood hwin
    obtain ⟨n,b,hn',_,he⟩ := hgood
    have hg : good (countsOf (R (x,y))) := by
      change R (x,y) = fieldOf n b at he
      rwa [he,countsOf_field hn'.1]
    change |i-W (countsOf (R (x,y)))| ≤ (d:ℤ) ∧
      count (N x) t r h ≤ count (countsOf (R (x,y))) t r a + d at hwin
    change Z x ≤ K (R (x,y))
    unfold K prize Z
    rw [indicator_of_mem (show _ ∈ {z | |i-W (countsOf z)| ≤ (d:ℤ)} from hwin.1),
      e, seen_eq hp hs hg]
    apply pow_le_pow_left
    exact_mod_cast hwin.2
  · have eq : (∫⁻ x, Y x ∂μ) = byWinner μ N t r j a (W ∘ N) d i := by
      rw [← prize_integral hp hs hn]
      exact (lintegral_prod _ mY.aemeasurable).symm.trans (redraw_lintegral hc S hu mK)
    rw [← eq,charge,← lintegral_const_mul' _ _ hε]
    refine lintegral_mono_ae ?_
    filter_upwards [hn] with x hx
    by_cases hxG : x ∈ G
    · rw [indicator_of_mem hxG,Nat.cast_zero,add_zero]
      simpa only [Z,seen_eq hp hs hx,count] using (show ε * Z x ≤ Y x from hxG.2)
    · rw [indicator_of_notMem hxG,mul_zero]
      exact bot_le

end TetrominoDeposition.Sh.AnchorMoment
