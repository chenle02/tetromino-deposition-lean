/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.Fill

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorCylinder
open Graphical Shells Anchor Exchange Cuts Refill AnchorTestCount
open Shells.Variables (Scales)
universe u

namespace LocalPrice

open Cell Cell.Competition Cell.BoxRedraw
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {m n : Counts} {J : Set ℤ} {a b : Time}

/-- The mark choice is deterministic. We use two streams to invoke
the field law even when the second sample is itself a splice. -/
def raw (J : Set ℤ) (a b : Time) (w : Counts × Counts) :=
  redraw J a b (fieldOf w.1 allSticky) (fieldOf w.2 allSticky)

lemma raw_meas (J : Set ℤ) (a b : Time) : Measurable (raw J a b) := by
  have h : Measurable (fun n : Counts => fieldOf n allSticky) :=
    Measurable.of_eval fun z =>
      ((stream_measurable z.2).comp (measurable_id.prodMk measurable_const)).eval
  exact (redraw_meas J a b).comp (h.prodMap h)

/-- Transferring the null hull of bad records avoids asserting that
good is measurable on the uncountable raw clock space. -/
lemma nested_good (hc : Clocks P N) {M : Ω × Ω → Counts} (hm : Measurable M)
    (hl : (P.prod P).map M = P.map N) (hg : ∀ᵐ y ∂P.prod P, good (M y))
    (J : Set ℤ) (hab : a ≤ b) :
    ∀ᵐ x ∂P, ∀ᵐ y ∂P.prod P, good (mix J a b (N x) (M y)) := by
  have h := Mix.plain_clocks hc
  obtain ⟨T,hT,h₀,hbad⟩ := field_hull.{u} h (Bad := fun n _ => ¬good n) (e := 0) (by
    intro Ω' _ P' _ N' B' h'
    exact (ae_iff.mp (depth_and_good h'.1).2).le)
  let V := raw J a b ⁻¹' T
  have hv : MeasurableSet V := raw_meas J a b hT
  have hpair : ((P.map N).prod (P.map N)) V = 0 := by
    rw [Measure.map_prod_map _ _ hc.1 hc.1,Measure.map_apply (hc.1.prodMap hc.1) hv]
    let X := clocksOf N (fun _ => allSticky)
    let Y := fun w : Ω × Ω => redraw J a b (X w.1) (X w.2)
    have mx := clocks_meas h
    have my : Measurable Y := (redraw_meas J a b).comp
      ((mx.comp measurable_fst).prodMk (mx.comp measurable_snd))
    change (P.prod P) (Y ⁻¹' T) = 0
    rw [← Measure.map_apply my hT,show (P.prod P).map Y = P.map X from redraw_law h J hab,
      Measure.map_apply mx hT]
    exact le_antisymm h₀ bot_le
  have hzero : (P.prod (P.prod P)) (Prod.map N M ⁻¹' V) = 0 := by
    rw [← Measure.map_apply (hc.1.prodMap hm) hv,← Measure.map_prod_map _ _ hc.1 hm,hl,hpair]
  have het := Measure.ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.mp hzero)
  filter_upwards [(depth_and_good hc).2,het] with x hx hxy
  filter_upwards [hxy,hg] with y hy hy'
  by_contra hn
  exact hy (hbad _ (Slab.redraw_sites hab (field_sites hx.1 allSticky)
    (field_sites hy'.1 allSticky)) hn)

variable {l r s t : ℝ} {o u f J' : Counts}

/-- Replacing a subinterval of the fresh slab agrees at every launch
with first forming the slab, then replacing that subinterval. -/
lemma splices_inside (h : Icc s t ⊆ Icc l r)
    (hold : Splice m o n l r) (hsub : Splice u n f s t) (hnew : Splice J' o u l r) :
    Splice J' m f s t := by
  refine ⟨hnew.1,hold.1,hsub.2.2.1,fun i v => ?_⟩
  by_cases hv : -(v:ℝ) ∈ Icc s t
  · simp only [hnew.2.2.2,h hv,ite_true,hsub.2.2.2,hv]
  simp only [hnew.2.2.2,hold.2.2.2,hsub.2.2.2,hv,ite_false]

/-- The exterior can be fixed before drawing the full time strip.
For almost every such exterior, the middle subpiece can be drawn
afresh on an independent sample. -/
lemma nested_strip (hc : Clocks P N) (hl : l ≤ r) (hr : r ≤ 0)
    (hs : s ≤ t) (ht : t ≤ 0) (hi : Icc s t ⊆ Icc l r) :
    ∀ᵐ x ∂P, ∀ᵐ w ∂P.prod P,
      Splice (mix univ (-r).toNNReal (-l).toNNReal (N x) (strip N s t w))
        (strip N l r (x,w.1)) (N w.2) s t := by
  obtain ⟨hm,hlaw,hw⟩ := strip_law hc hs ht
  have ha := Real.toNNReal_mono (neg_le_neg hl)
  let A := (-r).toNNReal
  have hq := ae_all_iff.mpr fun i => quiet_at hc i A
  have h₁ := Measure.quasiMeasurePreserving_fst (ν := P) |>.ae hq
  have h₂ := Measure.quasiMeasurePreserving_snd (μ := P) |>.ae hq
  have hgood := nested_good hc hm hlaw (hw.mono fun _ h => h.1) univ ha
  filter_upwards [hgood,hq,Measure.ae_ae_of_ae_prod (strip_law hc hl hr).2.2] with x hg hx he
  filter_upwards [hg,hw,h₁,h₂,Measure.quasiMeasurePreserving_fst (ν := P) |>.ae he]
    with w hnew hsub q₁ q₂ hold
  have hqa (i : ℤ) : ¬ring (strip N s t w) i A := by
    rw [hsub.2.2.2]
    split
    · exact q₂ i
    exact q₁ i
  apply splices_inside hi hold hsub
  refine ⟨hnew,hold.2.1,hsub.1,fun i v => ?_⟩
  simpa only [mem_univ,true_and,reverse_mem hr hl v] using
    mix_ring ha hold.2.1.1 hsub.1.1 hx hqa hnew i v

end LocalPrice
end TetrominoDeposition.Sh.AnchorCylinder
