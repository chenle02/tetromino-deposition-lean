/-
Le Chen. A redrawn field is almost surely the field of good clocks, quiet at a fixed time.
Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.SlabWinSet
public import TetrominoDeposition.Cell.QuietCut

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter TopologicalSpace
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell.Slab

open Graphical SpatialTest BoxRedraw Redraw Competition

lemma quiet_of_ring {n : Counts} (hn : regular n) {c : Time} (h : ∀ z, ¬ ring n z c) :
    Quiet n c := by
  intro z
  rcases eq_or_ne c 0 with rfl | hc
  · have : (𝓝[<] (0:Time)) = ⊥ := by
      rw [show Iio (0:Time) = ∅ from Iio_bot, nhdsWithin_empty]
    rw [this]; exact eventually_bot
  · have hc : 0 < c := pos_iff_ne_zero.2 hc
    obtain ⟨q,hq,g⟩ := left_near (hn z).2.1 hc
    have e : leftLim (n z) c = n z c :=
      le_antisymm ((hn z).2.1.leftLim_le le_rfl) (not_lt.1 fun k => h z ⟨hc,k⟩)
    filter_upwards [Ioo_mem_nhdsLT hq] with v hv
    rw [g v hv.1.le hv.2, e]

lemma cadlag_ext {f g : Time → ℕ} (hf : IsCadlag f) (hg : IsCadlag g)
    (h : ∀ r : ℕ, f (denseSeq Time r) = g (denseSeq Time r)) : f = g := by
  funext t
  obtain ⟨r₁,k₁,f₁⟩ := right_near hf t
  obtain ⟨r₂,k₂,f₂⟩ := right_near hg t
  obtain ⟨_,⟨b,rfl⟩,b₁,b₂⟩ := (denseRange_denseSeq Time).exists_between (lt_min k₁ k₂)
  rw [← f₁ _ b₁.le (b₂.trans_le (min_le_left _ _)), ← f₂ _ b₁.le (b₂.trans_le (min_le_right _ _)),
    h b]

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}

theorem redraw_real (h : MarkedClocks α μ N M) (S : Set ℤ) {a s : Time} (has : a ≤ s) (c : Time) :
    ∀ᵐ p ∂(μ.prod μ), ∃ (n' : Counts) (b' : Bits), good n' ∧ Quiet n' c ∧
      redraw S a s (clocksOf N M p.1) (clocksOf N M p.2) = fieldOf n' b' := by
  obtain ⟨T,hT,hT0,hc⟩ := field_hull.{u} h
    (Bad := fun n _ => ¬ (good n ∧ ∀ z, ¬ ring n z c)) (e := 0) (by
      intro Ω' _ P' _ N' B' h'
      refine le_of_eq (ae_iff.1 ?_)
      filter_upwards [(depth_and_good h'.1).2, ae_all_iff.2 fun z => quiet_at h'.1 z c]
        with ω h₁ h₂
      exact ⟨h₁,h₂⟩)
  let D : Set ClockField :=
    ⋂ p : Tag, ⋂ r : ℕ, {x | reread x p (denseSeq Time r) = x p (denseSeq Time r)}
  have hD : MeasurableSet D := by
    refine MeasurableSet.iInter fun p => MeasurableSet.iInter fun r => measurableSet_eq_fun ?_ ?_
    · exact (show Measurable fun y : ClockField => y p (denseSeq Time r) by fun_prop).comp reread_meas
    · fun_prop
  have m := clocks_meas h
  have mX : Measurable fun w : Ω × Ω => redraw S a s (clocksOf N M w.1) (clocksOf N M w.2) :=
    (redraw_meas S a s).comp ((m.comp measurable_fst).prodMk (m.comp measurable_snd))
  have hE : MeasurableSet (T ∪ Dᶜ) := hT.union hD.compl
  have z : μ (clocksOf N M ⁻¹' (T ∪ Dᶜ)) = 0 := by
    rw [preimage_union]
    refine measure_union_null (le_antisymm hT0 zero_le) ?_
    change μ {ω | ¬ clocksOf N M ω ∈ D} = 0
    rw [← ae_iff]
    filter_upwards [regular_ae h.1] with ω hn
    refine mem_iInter.2 fun p => mem_iInter.2 fun r => ?_
    change reread (fieldOf (N ω) (M ω)) p _ = fieldOf (N ω) (M ω) p _
    rw [reread_field hn]
  have z' : (μ.prod μ) ((fun w : Ω × Ω =>
      redraw S a s (clocksOf N M w.1) (clocksOf N M w.2)) ⁻¹' (T ∪ Dᶜ)) = 0 := by
    rw [← Measure.map_apply mX hE, redraw_law h S has, Measure.map_apply m hE, z]
  have g : ∀ᵐ p ∂(μ.prod μ), redraw S a s (clocksOf N M p.1) (clocksOf N M p.2) ∉ T ∪ Dᶜ :=
    measure_eq_zero_iff_ae_notMem.1 z'
  filter_upwards [g, Measure.quasiMeasurePreserving_fst.ae (regular_ae h.1),
    Measure.quasiMeasurePreserving_snd.ae (regular_ae h.1)] with p hp h₁ h₂
  have hx : SitePaths (redraw S a s (clocksOf N M p.1) (clocksOf N M p.2)) :=
    redraw_sites has (field_sites h₁ _) (field_sites h₂ _)
  rw [mem_union, not_or, notMem_compl_iff] at hp
  have k := not_not.1 (mt (hc _ hx) hp.1)
  refine ⟨countsOf (redraw S a s (clocksOf N M p.1) (clocksOf N M p.2)),
    markOf (redraw S a s (clocksOf N M p.1) (clocksOf N M p.2)),k.1,quiet_of_ring k.1.1 k.2,?_⟩
  funext q
  refine (cadlag_ext (field_sites k.1.1 _ q).2.2 (hx q).2.2 fun r => ?_).symm
  exact mem_iInter.1 (mem_iInter.1 hp.2 q) r

/-- The clocks after s do not see a redraw before s. -/
lemma redraw_prefix {S : Set ℤ} {a e s : Time} (hae : a ≤ e) (hes : e ≤ s) {x : ClockField}
    (hx : SitePaths x) (y : ClockField) : prefixAt s (redraw S a e x y) = prefixAt s x := by
  funext p t
  simp only [prefixAt, restart]
  have hst : s ≤ s + t := le_self_add
  by_cases hp : p.1 ∈ S
  · rw [redraw_on hae (hx p).1 hp, redraw_on hae (hx p).1 hp,
      min_eq_right ((hae.trans hes).trans hst), min_eq_right (hae.trans hes),
      min_eq_right (hes.trans hst), min_eq_right hes, max_eq_left (hes.trans hst), max_eq_left hes]
    have := (hx p).2.1 hst
    have := (hx p).2.1 hes
    omega
  · rw [redraw_off (hx p).1 hp, redraw_off (hx p).1 hp]

end TetrominoDeposition.Cell.Slab
