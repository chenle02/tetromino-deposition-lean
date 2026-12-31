/-
Le Chen. The first hit of a normalized flat fluctuation is an envelope record. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.Envelope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages.Diagram

private lemma first_level {T L : ℝ} {f : ℝ → ℝ} (hT : 1 ≤ T)
    (hf : ContinuousOn f (Icc 1 T)) (h₁ : f 1 ≤ L) (h₂ : L ≤ f T) :
    ∃ t ∈ Icc 1 T, f t = L ∧ ∀ r ∈ Icc 1 t, f r ≤ L := by
  have hc : IsCompact {r ∈ Icc 1 T | f r = L} :=
    isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_eq hf continuousOn_const) (fun _ h => h.1)
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc hT hf (show L ∈ Icc (f 1) (f T) from ⟨h₁,h₂⟩)
  obtain ⟨t,⟨ht,ht'⟩,hle⟩ := hc.exists_isLeast ⟨r,hr,he⟩
  refine ⟨t,ht,ht',?_⟩
  intro s hs
  have hsT := hs.2.trans ht.2
  by_contra! h
  have hs' := hf.mono (Icc_subset_Icc_right hsT)
  obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc hs.1 hs' (show L ∈ Icc (f 1) (f s) from ⟨h₁,h.le⟩)
  have hts := (hle (show v ∈ {r ∈ Icc 1 T | f r = L} from
    ⟨⟨hv.1,hv.2.trans hsT⟩,hv'⟩)).trans hv.2
  exact h.ne (ht'.symm.trans (congrArg f (le_antisymm hts hs.2)))

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {a b C L T : ℝ}

lemma gap_hits_first (hb : X.ScoreBounds a b C) (ha : 0 < a)
    (hT : 1 ≤ T) (hL : 2+C ≤ L) (hg : L ≤ (1+X.fluct T 0)/T^((1:ℝ)/8)) :
    ∃ t ∈ Icc 1 T, (1+X.fluct t 0)/t^((1:ℝ)/8) = L ∧
      ∀ r ∈ Icc 1 t, (1+X.fluct r 0)/r^((1:ℝ)/8) ≤ L := by
  have hh := hb.1 0 (by rw [abs_zero]; linarith only [ha])
  have hf : ContinuousOn (fun r => X.fluct r 0) (Icc 1 T) :=
    hh.2.1.mono fun _ hr => zero_le_one.trans hr.1
  have hp (r : ℝ) (hr : r ∈ Icc 1 T) := zero_lt_one.trans_le hr.1
  refine first_level (f := fun r => (1+X.fluct r 0)/r^((1:ℝ)/8)) hT
    ((continuousOn_const.add hf).div₀ ((continuousOn_id' _).rpow_const
      fun r hr => Or.inl (hp r hr).ne') fun r hr => (Real.rpow_pos_of_pos (hp r hr) _).ne') ?_ hg
  have h := (hh.1 1 zero_le_one).2.2
  rw [Real.sqrt_one,mul_one] at h
  rw [Real.one_rpow,div_one]
  linarith only [h,hL]

lemma gap_hits_envelope (hb : X.ScoreBounds a b C) (ha : 0 < a) (hT : 1 ≤ T)
    (he : (1+X.fluct T 0)/T^((1:ℝ)/8) = L)
    (hle : ∀ r ∈ Icc 1 T, (1+X.fluct r 0)/r^((1:ℝ)/8) ≤ L) :
    X.envelope 0 (1/8) T = 1+X.fluct T 0 := by
  have hu : |(0:ℝ)| ≤ a := (abs_zero (α := ℝ)).le.trans ha.le
  have ht := zero_lt_one.trans_le hT
  apply le_antisymm
  · obtain ⟨r,hr,hr'⟩ := envelope_attained (θ := 1/8) hb hu hT
    have h := (le_div_iff₀ (Real.rpow_pos_of_pos ht _)).mp ((hle r hr).trans_eq he.symm)
    rw [hr',Real.div_rpow ht.le (zero_le_one.trans hr.1),mul_div_assoc']
    rwa [div_mul_eq_mul_div] at h
  simpa only [div_self ht.ne',Real.one_rpow,mul_one] using
    le_envelope (θ := 1/8) hb hu (right_mem_Icc.mpr hT)

end TetrominoDeposition.Ages.Diagram
