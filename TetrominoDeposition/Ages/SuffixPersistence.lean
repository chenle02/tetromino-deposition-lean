/-
Le Chen. Left persistence in suffix duration and rational tests. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.SuffixRoute
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

namespace TetrominoDeposition.Ages

open Graphical Cell

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {p e u q : ℝ} {x y : ℤ}

lemma physical_mono (X : Diagram Ω) : Monotone X.physical :=
  fun _ _ h => Real.toNNReal_mono (div_le_div_of_nonneg_right h X.pos.le)

lemma continuous_physical (X : Diagram Ω) : Continuous X.physical :=
  continuous_real_toNNReal.comp (continuous_id.div_const _)

lemma suffix_weight (X : Diagram Ω) (hp : 0 ≤ p) (hpe : p ≤ e) (x y : ℤ) (ω : Ω) :
    X.slabWeight (e-p) p x y ω =
      passage (X.N ω) (marks (X.B ω)) (X.physical (e-p)) (X.physical e) x y := by
  rw [slabWeight,slab_start,X.slab_finish (sub_nonneg.mpr hpe) hp,sub_add_cancel]

/-- Close to p from below, the integer reward and both sites are unchanged.
Only the deterministic drift varies. -/
lemma HasScore.persist (h : X.HasScore (e-p) p u x y ω q)
    (hn : good (X.N ω)) (hp : 0 < p) (hpe : p ≤ e) :
    ∃ c ∈ Ico 0 p, ∀ t ∈ Ioc c p, X.HasScore (e-t) t u x y ω (q + X.drift*(p-t)) := by
  obtain ⟨k,hk,rfl⟩ := h
  change X.slabWeight (e-p) p x y ω = ↑k at hk
  rw [suffix_weight X hp.le hpe] at hk
  obtain ⟨d,hd,hs⟩ := suffix_passage hn (X.physical_mono (sub_le_self _ hp.le)) hk
  have hc : Continuous (fun t : ℝ => X.physical (e-t)) :=
    X.continuous_physical.comp (continuous_const.sub continuous_id)
  have hm : {t : ℝ | X.physical (e-t) < d} ∈ 𝓝 p :=
    (hc.tendsto p) (Iio_mem_nhds hd)
  obtain ⟨c,hc',hsub⟩ := exists_Ioc_subset_of_mem_nhds' hm hp
  refine ⟨c,hc',?_⟩
  intro t ht
  have ht₀ := hc'.1.trans ht.1.le
  refine ⟨k,?_,by ring⟩
  change X.slabWeight (e-t) t x y ω = ↑k
  rw [suffix_weight X ht₀ (ht.2.trans hpe)]
  exact hs _ ⟨X.physical_mono (sub_le_sub le_rfl ht.2),hsub ht⟩
    (X.physical_mono (sub_le_self _ ht₀))

/-- A strict test against any continuous threshold admits a rational
duration with the same starting and ending sites. Zero is tested directly. -/
lemma HasScore.rational (h : X.HasScore (e-p) p u x y ω q)
    (hn : good (X.N ω)) (hp : 0 ≤ p) (hpe : p ≤ e)
    {g : ℝ → ℝ} (hg : Continuous g) (hs : g p < q) :
    ∃ t : ℚ, (t : ℝ) ∈ Icc 0 p ∧ ∃ b, X.HasScore (e-t) t u x y ω b ∧ g t < b := by
  rcases hp.eq_or_lt with hzero | hpos
  · subst p
    exact ⟨0,by simp,q,by simpa only [Rat.cast_zero] using h,by simpa only [Rat.cast_zero] using hs⟩
  obtain ⟨c,hc,hkeep⟩ := h.persist hn hpos hpe
  have hc' : Continuous (fun t : ℝ => q + X.drift*(p-t)) :=
    continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id))
  have hm : {t : ℝ | g t < q + X.drift*(p-t)} ∈ 𝓝 p :=
    (isOpen_lt hg hc').mem_nhds (by simpa using hs)
  obtain ⟨d,hd,htest⟩ := exists_Ioc_subset_of_mem_nhds' hm hc.2
  obtain ⟨t,ht₁,ht₂⟩ := exists_rat_btwn hd.2
  have ht : (t : ℝ) ∈ Ioc c p := ⟨hd.1.trans_lt ht₁,ht₂.le⟩
  exact ⟨t,⟨hc.1.trans ht.1.le,ht.2⟩,_,hkeep t ht,htest ⟨ht₁,ht₂.le⟩⟩

end Diagram

end TetrominoDeposition.Ages
