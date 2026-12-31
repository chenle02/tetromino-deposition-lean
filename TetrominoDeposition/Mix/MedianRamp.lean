/-
Le Chen. `UniformRamps` from `UniformResample`: the choice of the side and the level, and the
comparisons of the ramps. The library's lemmas on ramps speak of random variables only and are
used at sticky ages. Book, L:power-ramp and L:power-ramp-change.
-/
module

public import TetrominoDeposition.Mix.MedianModel
public import TetrominoDeposition.Mix.SpeedGrid
public import TetrominoDeposition.Mix.SpeedSize

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Mix

open Ages Cell Cell.Chord Graphical

section Copies

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

lemma zero_law {N' : S → Counts} {B' : S → Bits} (hc : MarkedClocks X.α X.law N' B')
    (T u : ℝ) : IdentDistrib (fun ω => zeroScore X T u (N' ω, marks (B' ω)))
      (zeroScore X T u ∘ reading X) X.law X.law :=
  (record_law X.clocks hc (X.physical T) (u / X.d)).comp
    (u := fun x : ℝ => X.d * x - X.α * X.drift * X.physical T) (by fun_prop)

/-- The bound for one replaced piece also holds for the translation of the piece. -/
lemma slide_change {T u Y p : ℝ} {t s : Time}
    (h : ∀ (N' : S → Counts) (B' : S → Bits), MarkedClocks X.α X.law N' B' →
      (∀ᵐ ω ∂X.law, SameBeyond (X.physical T) t s (reading X ω) (N' ω, marks (B' ω))) →
      X.law.real {ω | Y < |(zeroScore X T u ∘ reading X) ω -
        zeroScore X T u (N' ω, marks (B' ω))|} ≤ p) (k : ℤ) :
    X.law.real {ω | Y < |(zeroScore X T u ∘ reading X) ω -
      (zeroScore X T u ∘ slideRecord t s k ∘ reading X) ω|} ≤ p := by
  obtain ⟨N',B',hc,hh,he⟩ := slide_copy X.clocks t s (X.physical T) k
  refine le_trans (le_of_eq (measureReal_congr ?_)) (h N' B' hc hh)
  filter_upwards [he] with ω hw
  change Y < |_ - zeroScore X T u (slideRecord t s k (reading X ω))| ↔
    Y < |_ - zeroScore X T u (N' ω, marks (B' ω))|
  rw [hw]
  rfl

end Copies

theorem ramps_of_resample.{v} (hr : UniformResample.{v}) : UniformRamps.{v} := by
  intro b hb
  obtain ⟨D,hD,H₁,hd⟩ := hr b hb
  obtain ⟨H₂,big⟩ := eventually_atTop.mp
    ((tendsto_natCast_atTop_atTop.eventually (base_eventually D)).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop (2040000:ℝ)))
  refine ⟨rampCost D,by linarith [(ramp_cost hD).1],max H₁ H₂,fun H hH => ?_⟩
  obtain ⟨T₁,hT₁,hx⟩ := hd H ((le_max_left _ _).trans hH)
  obtain ⟨hA,hB⟩ := big H ((le_max_right _ _).trans hH)
  have hq : 100 ≤ momentOrder H := le_trans (by norm_num : (100:ℝ) ≤ 204000)
    (high_power (by linarith : 204000 ≤ (H:ℝ)) (j:=10) (by decide))
  have hp : (0:ℝ) < H := by linarith
  have hδ : 0 < 1/(H:ℝ)^4 := by positivity
  obtain ⟨D',hD',hu⟩ := power_tail.{v} b hb _ _ hδ (by linarith : 0 < 4*momentOrder H)
  obtain ⟨T₂,cut⟩ := eventually_atTop.mp
    ((uniform_cutoff (1 + 8 * (Real.exp 1 + 1)) b (periodRatio H)).and
      ((tendsto_rpow_atTop hδ).eventually_ge_atTop (3*base H*(4+2*D'))))
  refine ⟨max T₁ T₂,hT₁.trans (le_max_left _ _),?_⟩
  intro S _ X a ha T hT K ζ hz hz' A R q h hK w hw hs F B m hmed hl
  have h₁ := (le_max_left _ _).trans hT
  obtain ⟨ht,ht'⟩ := cut T ((le_max_right _ _).trans hT)
  have hT1 : 1 ≤ T := hT₁.trans h₁
  have hT0 : 0 ≤ T := zero_le_one.trans hT1
  obtain ⟨hv,-,hsym,h0⟩ := sticky_speed X
  have he := fun y => (hsym y).1
  have ht := ht X.speed a h0 ha.2.1 (margin_rate (zero_lt_one.trans_le hb) ha).2
  have ho := range_order hB hK.1 hz hz'
  have hF : F = X.score 0 T w 0 := zero_score X hT0 w
  have hf : AEMeasurable F X.law := (zero_law X X.clocks T w).aemeasurable_snd
  have hwb : |w| ≤ b := hw.le.trans ha.2.1
  obtain ⟨c,z,r,hr,hs,hl'⟩ := score_selection (c := T * X.speed w)
    ho.valid hv he hw hT1 hq ho.big (zero_lt_one.trans_le hD') ht' hf hmed
    (by rw [hF]; exact hK.2 T hT1 w hw 0) hs hl
    (by rw [hF]; exact hu S X T w 0 hT1 hwb)
  let Z := fun t => heightScale h X.speed a w t r
  let W := fun t => widthScale h X.speed a w t r
  let Ts : Time := ⟨T,hT0⟩
  have hy : RampScales Ts R (fun t => Z t) :=
    ramp_scales (T := Ts) hv he hB hK.1 hz hz' ht hr
  obtain ⟨sel,h₂,h₃⟩ := chosen_facts hs hl' hq hr.2.2.1 hy.main hD
  obtain ⟨h₄,h₅⟩ := hx S X a ha T h₁ K ζ hz hz' hK w r hr
  have hA1 : 1 ≤ A := hD.trans hA
  have hR : 1 ≤ R := hA1.trans ho.base_le
  have piece (s : ℝ) (hs0 : T/R ≤ s) (i j : ℕ) (hi : i < j) (hj : (j:ℝ) * s = T) :
      ∃ hs1 : 0 ≤ s, (⟨s,hs1⟩ : Time) ≤ Ts ∧ (j:Time) * ⟨s,hs1⟩ = Ts := by
    have hs1 : 0 ≤ s := (div_nonneg hT0 (zero_le_one.trans hR)).trans hs0
    have hjs : (j:Time) * ⟨s,hs1⟩ = Ts := by
      apply NNReal.coe_injective
      change ((j:Time):ℝ) * s = T
      rw [NNReal.coe_natCast]
      exact hj
    exact ⟨hs1,(grid_duration hi hjs).1,hjs⟩
  refine ⟨c,z,r,hr,h₂,h₃,?_,?_⟩
  · intro s hs0 i j hi hj N' B' hc F' hout
    obtain ⟨hs1,hst,-⟩ := piece s hs0 i j hi hj
    obtain ⟨hy',hY,-⟩ := hy.piece ⟨s,hs1⟩ hs0 hst
    change 0 < Z s at hy'
    change Z T ≤ R * Z s at hY
    have hZ := hY.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hy'.le
      (one_le_pow₀ (n:=2) hA1)) (zero_le_one.trans hR))
    exact sel.change (zero_law X hc T w) hR hZ hD
      (raised_cap (F:=F) (U:=F') hR sel.price hA1 hA hy' (h₄ s hs0 i j hi hj N' B' hc hout))
  · intro s l e hl0 hsl hel j hj hjs k hk L
    have hR0 := zero_le_one.trans hR
    have hl1 : 0 ≤ l := (div_nonneg hT0 hR0).trans hl0
    have hA0 : 0 ≤ A := zero_le_one.trans hA1
    have hs1 : 0 ≤ s := by rw [hsl]; positivity
    have he1 : 0 ≤ e := by rw [hel]; positivity
    obtain ⟨g₁,g₂,g₃⟩ := scale_lengths (l := ⟨l,hl1⟩) (s := ⟨s,hs1⟩) (d := ⟨e,he1⟩) hA1 hsl hel
    have hu' : T/R ≤ e := hl0.trans g₁
    have hv' : T/R ≤ s := hu'.trans g₂
    obtain ⟨_,hst,hjT⟩ := piece s hv' 0 j hj hjs
    have hdt := g₂.trans hst
    have hj' := parents_le (T := Ts) (s := ⟨s,hs1⟩) hy.time hR hv' hjT
    have hy' := (hy.piece ⟨s,hs1⟩ hv' hst).1
    obtain ⟨hW,hW',-⟩ := hy.piece ⟨e,he1⟩ hu' hdt
    have hprod := parent_product (s := ⟨s,hs1⟩) (d := ⟨e,he1⟩) hy hA1 hv' hu' hst hdt g₃ hjT
    refine shift_total hD hA1 ho.base_le hj' sel.price hy' hW hprod fun i hi => ?_
    have h4 : l * A^2000 ≤ T := hsl.symm.trans_le hst
    have hin : (i:ℝ) * s + s ≤ T := by
      have : ((i:ℝ) + 1) * s ≤ j * s :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hs1
      linarith
    obtain ⟨hg,hg'⟩ := h₅ (i*s) s l e (by positivity) hs1 hin hl0 h4 hel k hk
    rw [← physical_mul X i hs1] at hg hg'
    have h5 := first_ramp_change sel hg hR hD hA1 hW hW' hg'
    have h6 := slide_change X (h₄ s hv' i j hi hjs) k
    exact ⟨h5.1,h5.2,second_change sel hg hR hA1 hA hy' h6 h5.2⟩

end TetrominoDeposition.Mix
