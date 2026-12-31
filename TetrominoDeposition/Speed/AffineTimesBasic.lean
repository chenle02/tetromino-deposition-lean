/-
Le Chen. Basic facts on the size functions a = `recordSize` and
D = `horizonScale` of unit (iv): a is finite, at least 1 and nondecreasing,
grows at most like A + s^{3/4}, and the set defining D is bounded above.
-/
module

public import TetrominoDeposition.Speed.AffineTimesTarget
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section
noncomputable section

open Filter Set Topology

namespace TetrominoDeposition.Speed

variable {m : ℝ → ℝ}

lemma record_bdd (hc : ContinuousOn m (Ici 0)) (s : ℝ) : BddAbove (m '' Icc 0 s) :=
  isCompact_Icc.bddAbove_image (hc.mono Icc_subset_Ici_self)

lemma le_recordSize (hc : ContinuousOn m (Ici 0)) {s j : ℝ} (hj : j ∈ Icc 0 s) :
    1 + m j ≤ recordSize m s := by
  unfold recordSize
  linarith [le_csSup (record_bdd hc s) (mem_image_of_mem m hj)]

lemma recordSize_le {s c : ℝ} (hs : 0 ≤ s) (h : ∀ j ∈ Icc 0 s, 1 + m j ≤ c) :
    recordSize m s ≤ c := by
  unfold recordSize
  have : sSup (m '' Icc 0 s) ≤ c - 1 :=
    csSup_le ⟨m 0, mem_image_of_mem m ⟨le_rfl, hs⟩⟩ (by
      rintro _ ⟨j, hj, rfl⟩
      linarith [h j hj])
  linarith

lemma recordSize_mono (hc : ContinuousOn m (Ici 0)) {s s' : ℝ} (hs : 0 ≤ s) (h : s ≤ s') :
    recordSize m s ≤ recordSize m s' :=
  recordSize_le hs fun _ hj => le_recordSize hc ⟨hj.1, hj.2.trans h⟩

lemma one_le_recordSize (hm : ∀ s, 0 ≤ s → 0 ≤ m s) (hc : ContinuousOn m (Ici 0)) {s : ℝ}
    (hs : 0 ≤ s) : 1 ≤ recordSize m s := by
  linarith [le_recordSize hc (show s ∈ Icc 0 s from ⟨hs, le_rfl⟩), hm s hs]

/-- (T/s)^β s^β = T^β. -/
lemma div_rpow_mul_rpow {T s : ℝ} (hT : 0 ≤ T) (hs : 0 < s) (p : ℝ) :
    (T / s) ^ p * s ^ p = T ^ p := by
  rw [Real.div_rpow hT hs.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hs p).ne']

/-- a(s) ≤ A + s^{3/4} for every s ≥ 0, with 1 ≤ A. -/
lemma recordSize_growth (hm : ∀ s, 0 ≤ s → 0 ≤ m s) (hc : ContinuousOn m (Ici 0))
    (ht : Tendsto (fun s => m s / s ^ ((3 : ℝ) / 4)) atTop (𝓝 0)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ s, 0 ≤ s → recordSize m s ≤ A + s ^ ((3 : ℝ) / 4) := by
  obtain ⟨S, hS⟩ := eventually_atTop.1 (ht.eventually_le_const zero_lt_one)
  set S' := max S 1
  refine ⟨recordSize m S', one_le_recordSize hm hc (by positivity), fun s hs => ?_⟩
  have hA := one_le_recordSize hm hc (show 0 ≤ S' by positivity)
  have hsp : 0 ≤ s ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hs _
  refine recordSize_le hs fun j hj => ?_
  by_cases hjS : j ≤ S'
  · linarith [le_recordSize hc (show j ∈ Icc 0 S' from ⟨hj.1, hjS⟩)]
  · replace hjS := not_le.1 hjS
    have hj0 : 0 < j := lt_of_lt_of_le one_pos ((le_max_right S 1).trans hjS.le)
    have h1 : m j ≤ j ^ ((3 : ℝ) / 4) :=
      (div_le_one (Real.rpow_pos_of_pos hj0 _)).1 (hS j ((le_max_left S 1).trans hjS.le))
    have h2 : j ^ ((3 : ℝ) / 4) ≤ s ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow hj0.le hj.2 (by norm_num)
    linarith

/-- The set defining D(T) is bounded above for T > 0. -/
lemma horizon_bdd (hm : ∀ s, 0 ≤ s → 0 ≤ m s) (hc : ContinuousOn m (Ici 0))
    (ht : Tendsto (fun s => m s / s ^ ((3 : ℝ) / 4)) atTop (𝓝 0)) {T : ℝ} (hT : 0 < T) :
    BddAbove ((fun s => (T / s) ^ ((3 : ℝ) / 4) * recordSize m s) '' Ici T) := by
  obtain ⟨A, hA, hg⟩ := recordSize_growth hm hc ht
  refine ⟨A + T ^ ((3 : ℝ) / 4), ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have hs0 : 0 < s := lt_of_lt_of_le hT hs
  have hq0 : 0 ≤ (T / s) ^ ((3 : ℝ) / 4) := Real.rpow_nonneg (div_nonneg hT.le hs0.le) _
  have hq1 : (T / s) ^ ((3 : ℝ) / 4) ≤ 1 :=
    Real.rpow_le_one (div_nonneg hT.le hs0.le) ((div_le_one hs0).2 hs) (by norm_num)
  calc (T / s) ^ ((3 : ℝ) / 4) * recordSize m s
      ≤ (T / s) ^ ((3 : ℝ) / 4) * (A + s ^ ((3 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left (hg s hs0.le) hq0
    _ = (T / s) ^ ((3 : ℝ) / 4) * A + T ^ ((3 : ℝ) / 4) := by
        rw [mul_add, div_rpow_mul_rpow hT.le hs0]
    _ ≤ A + T ^ ((3 : ℝ) / 4) := by
        linarith [mul_le_of_le_one_left (by linarith : (0 : ℝ) ≤ A) hq1]

lemma le_horizon (hm : ∀ s, 0 ≤ s → 0 ≤ m s) (hc : ContinuousOn m (Ici 0))
    (ht : Tendsto (fun s => m s / s ^ ((3 : ℝ) / 4)) atTop (𝓝 0)) {T s : ℝ} (hT : 0 < T)
    (hs : T ≤ s) : (T / s) ^ ((3 : ℝ) / 4) * recordSize m s ≤ horizonScale m T :=
  le_csSup (horizon_bdd hm hc ht hT) (mem_image_of_mem _ (show s ∈ Ici T from hs))

lemma horizon_le {T c : ℝ}
    (h : ∀ s, T ≤ s → (T / s) ^ ((3 : ℝ) / 4) * recordSize m s ≤ c) : horizonScale m T ≤ c :=
  csSup_le ⟨_, mem_image_of_mem _ (show T ∈ Ici T from le_rfl)⟩ (by
    rintro _ ⟨s, hs, rfl⟩
    exact h s hs)

/-- a(T) ≤ D(T): the term s = T. -/
lemma recordSize_le_horizon (hm : ∀ s, 0 ≤ s → 0 ≤ m s) (hc : ContinuousOn m (Ici 0))
    (ht : Tendsto (fun s => m s / s ^ ((3 : ℝ) / 4)) atTop (𝓝 0)) {T : ℝ} (hT : 0 < T) :
    recordSize m T ≤ horizonScale m T := by
  have := le_horizon hm hc ht hT (le_refl T)
  rwa [div_self hT.ne', Real.one_rpow, one_mul] at this

end TetrominoDeposition.Speed
