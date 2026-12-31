/-
Le Chen. Proof: two independent paths that stay close, cut into m panels,
put one of finitely many records of close middle sites on half of the panels. The numbers are
chosen before the space. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Shells.Interior.TwinApply
public import TetrominoDeposition.Shells.Interior.TwinBound
public import TetrominoDeposition.Shells.Crossings
import TetrominoDeposition.Shells.Interior.Hypotheses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Interior

open Cell (AxisZ)
open Shells
open Shells.Diameter (Data panel slab grid grid_card)
open Shells.Interior

universe v

section Records

/-- `twin_count` with the bound on the trials chosen before the space. -/
theorem pair_count {U : ℝ} (hu : 0 < U) : ∃ p : ℝ, 0 < p ∧
    ∀ (Ω : Type v) [MeasurableSpace Ω] (D : Data Ω) (a t : ℝ), 0 < t → ∀ E, TwinTrials D a t p E →
      ∀ (m : ℕ) (I : Finset ℤ),
        (D.μ.prod D.μ).real {Z | TwinRecord m I U (fun j i => Z ∈ E j i)} ≤
          I.card * Real.exp (-(m:ℝ)) := by
  obtain ⟨r, hr, hr', hw⟩ := twin_weight hu
  refine ⟨(r/2)^2, by positivity, ?_⟩
  intro Ω _ D a t ht E he m I
  let Codes := {d : Fin m → ℤ // ∑ j, |(d j:ℝ)| ≤ U*m}
  let F (i : ℤ) (d : Codes) := twinFrequent E m (twinRead i d.val)
  have hf (i : ℤ) : (D.μ.prod D.μ).real (⋃ d, F i d) ≤ Real.exp (-(m:ℝ)) := by
    refine twin_union (F i) (Real.exp_pos _).le fun s => ?_
    let e : Codes ↪ (Fin m → ℤ) := ⟨Subtype.val, Subtype.val_injective⟩
    have hs : ∀ d ∈ s.map e, ∑ j, |(d j:ℝ)| ≤ U*m := by
      intro d hd
      obtain ⟨c, _, rfl⟩ := Finset.mem_map.mp hd
      exact c.property
    have hh := hw m _ hs
    rw [Finset.sum_map] at hh
    exact (Finset.sum_le_sum fun d _ =>
      twin_frequent D ht hr hr' he (twinRead i d.val) m).trans hh
  have hs : {Z | TwinRecord m I U (fun j i => Z ∈ E j i)} ⊆ ⋃ i ∈ I, ⋃ d, F i d := by
    rintro Z ⟨b, hi, hv, J, hJ, hc, hj⟩
    let d : Codes := ⟨twinCode m b, (twinCode_variation m b).trans_le hv⟩
    refine mem_iUnion₂.mpr ⟨_, hi, mem_iUnion.mpr ⟨d, J, hJ, hc, fun j h => ?_⟩⟩
    change Z ∈ E j (twinRead (b 0) (twinCode m b) j)
    rw [twinRead_code m b (Finset.mem_range.mp (hJ h))]
    exact hj j h
  refine (measureReal_mono hs (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le I (fun i => ⋃ d, F i d)).trans
      ((Finset.sum_le_sum (fun i _ => hf i)).trans_eq ?_))
  rw [Finset.sum_const, nsmul_eq_mul]

variable {Ω : Type v} [MeasurableSpace Ω] (D : Data Ω)

/-- The records of close middle sites are rare. -/
theorem pair_records {a t U W b h p K : ℝ} {m : ℕ} (hK : 0 ≤ K) (ht : 0 < t)
    (hc : ∀ E, TwinTrials D a t p E → ∀ (m : ℕ) (I : Finset ℤ),
      (D.μ.prod D.μ).real {Z | TwinRecord m I U (fun j i => Z ∈ E j i)} ≤
        I.card * Real.exp (-(m:ℝ)))
    (hg : ∀ (s : ℝ) (y : ℤ), ∃ E, ReadsPair (fun Y : Cell.Copies =>
      let Z := Mid s t y (twinRadius U * W) b
      Near h (Z Y.1) (Z Y.2)) E ∧ (D.μ.prod D.μ).real E ≤ p) :
    (D.law.prod D.law).real {ω | TwinRecord m (grid (K*m+1)) U
      (fun j i => TwinNear a t W U b h j i (twinReadout D ω))} ≤ twinRate K m := by
  choose F hm hf using hg
  let E (j : ℕ) (i : ℤ) := F (a+j*t) (binCenter W i)
  have he (j i) : ReadsPair (TwinNear a t W U b h j i) (E j i) := hm _ _
  have hE : TwinTrials D a t p E := by
    refine fun j i => ⟨(he _ _).1, ?_, hf _ _⟩
    intro Y hy
    have hx := he j i
    refine ⟨⟨hx.1.preimage measurable_prodMk_right, ?_⟩,
      ⟨hx.1.preimage measurable_prodMk_left, ?_⟩⟩
    · intro V W' hv hw hl
      change ((V, Y) ∈ E j i) = ((W', Y) ∈ E j i)
      apply propext
      rw [hx.2 _ hv hy, hx.2 _ hw hy]
      simp only [TwinNear, Shells.Interior.mid_eq (a := a+j*t) (t := t) (binCenter W i)
        (twinRadius U * W) b hl]
    · intro V W' hv hw hl
      change ((Y, V) ∈ E j i) = ((Y, W') ∈ E j i)
      apply propext
      rw [hx.2 _ hy hv, hx.2 _ hy hw]
      simp only [TwinNear, Shells.Interior.mid_eq (a := a+j*t) (t := t) (binCenter W i)
        (twinRadius U * W) b hl]
  refine le_trans ?_ ((hc E hE m (grid (K*m+1))).trans (mul_le_mul_of_nonneg_right (grid_card
    (le_add_of_nonneg_left (mul_nonneg hK (Nat.cast_nonneg m)))) (Real.exp_pos _).le))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  rw [← (twin_map D).map_eq]
  refine le_trans (measure_mono_ae ?_)
    (Measure.le_map_apply (twin_map D).measurable.aemeasurable _)
  filter_upwards [twin_support D] with ω hω
  rintro ⟨u, h₄, h₅, J, hJ, hj, hh⟩
  exact ⟨u, h₄, h₅, J, hJ, hj, fun j hi =>
    ((he j (u j)).2 (twinReadout D ω) hω.1 hω.2).mpr (hh j hi)⟩

end Records

/-- The choice of the numbers for m panels. -/
structure PairFit (m : ℕ) (t W b K R H G L g : ℝ) : Prop where
  panels : 0 < m
  pos : 0 < t
  width : 0 < W
  unit : 0 < b
  starts : R ≤ m * W
  cost : H ≤ K * m * b
  losses : H + G ≤ m / 8 * L
  slack : 0 < L
  near : g ≤ W

section Sample

variable {X Y : AxisZ} {p q : History} {v a t W b K R H G L g h N : ℝ} {m : ℕ}

lemma pair_apply (hK : 0 ≤ K) (hN : 0 < N) (hfit : PairFit m t W b K R H G L g) (hg : g ≤ h)
    (hP : TwinReady X a t v (K*R) G m) (hQ : TwinReady Y a t v (K*R) G m)
    (he : ∀ z, ¬ Launch X (a+m*t) z) (hf : ∀ z, ¬ Launch Y (a+m*t) z)
    (hu : TwinControl X a t v (K*R) W b N m)
    (hp : Spaced v a (a+m*t) (K*R) H g X Y p q) :
    TwinRecord m (grid (K*m+1)) (4*(K+N))
      (fun j i => TwinNear a t W (4*(K+N)) L h j i (X, Y)) := by
  obtain ⟨⟨ha, hc⟩, hs, ⟨hd, hh⟩, hr, hw⟩ := hp
  have ht := hfit.pos
  have hm : (0:ℝ) < m := Nat.cast_pos.2 hfit.panels
  have hT : 0 < (m:ℝ)*t := by positivity
  obtain ⟨hp', hs', _, _, hc'⟩ := twin_trim (v := v) hP.1 hT he ha
  obtain ⟨hq', hr', _, _, hh'⟩ := twin_trim (v := v) hQ.1 hT hf hd
  have hw' := twin_restrict_close hP.1 hQ.1 ha.1 hd.1 hw (.inl rfl) (.inl rfl)
    (twin_within hT ha) (twin_within hT hd)
  refine twin_record ht hfit.panels hfit.width (by positivity) hfit.slack hP hQ hp' hq'
    (hs'.symm ▸ hs) (hr'.symm ▸ hr) (hc'.trans_le hc) (hh'.trans_le hh) hfit.losses hw' hfit.near
    hg ?_ ?_
  · exact twin_initial hK hfit.width hfit.starts hP.1 hp' (hs'.symm ▸ hs)
  · exact hu.bound hfit.unit hp' (hs'.symm ▸ hs) (hc'.trans_le (hc.trans hfit.cost))

end Sample

section Failures

variable {Ω : Type v} [MeasurableSpace Ω] (D : Data Ω)

lemma pair_exception (A B : Set Ω) (C E : Set (Ω × Ω))
    (he : ∀ᵐ z ∂D.law.prod D.law, z ∈ E → z.1 ∉ A → z.2 ∉ A → z.1 ∉ B → z ∈ C) :
    (D.law.prod D.law).real E ≤
      D.law.real A + D.law.real A + D.law.real B + (D.law.prod D.law).real C := by
  let V := A ×ˢ (univ : Set Ω)
  let W := (univ : Set Ω) ×ˢ A
  let U := B ×ˢ (univ : Set Ω)
  have hm : (D.law.prod D.law).real E ≤ (D.law.prod D.law).real (V ∪ W ∪ U ∪ C) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [he] with z hz h
    by_cases h₁ : z.1 ∈ A
    · exact .inl (.inl (.inl ⟨h₁, mem_univ _⟩))
    by_cases h₂ : z.2 ∈ A
    · exact .inl (.inl (.inr ⟨mem_univ _, h₂⟩))
    by_cases h₃ : z.1 ∈ B
    · exact .inl (.inr ⟨h₃, mem_univ _⟩)
    exact .inr (hz h h₁ h₂ h₃)
  have h1 := measureReal_union_le (μ := D.law.prod D.law) (V ∪ W ∪ U) C
  have h2 := measureReal_union_le (μ := D.law.prod D.law) (V ∪ W) U
  have h3 := measureReal_union_le (μ := D.law.prod D.law) V W
  have e1 : (D.law.prod D.law).real V = D.law.real A := by simp [V, measureReal_prod_prod]
  have e2 : (D.law.prod D.law).real W = D.law.real A := by simp [W, measureReal_prod_prod]
  have e3 : (D.law.prod D.law).real U = D.law.real B := by simp [U, measureReal_prod_prod]
  linarith

theorem pair_failure {a t W b K R H G L g h N δ ε : ℝ} {m : ℕ} (hK : 0 ≤ K) (hN : 0 < N)
    (hfit : PairFit m t W b K R H G L g) (hg : g ≤ h) (hq : Shells.Interior.Quiet D)
    (hf : D.law.real {ω | ¬ PanelFloor (D.read ω) a (m*t) D.v (K*R) G} ≤ δ)
    (hu : D.law.real {ω | ¬ TwinControl (D.read ω) a t D.v (K*R) W b N m} ≤ ε)
    (hh : (D.law.prod D.law).real {z | TwinRecord m (grid (K*m+1)) (4*(K+N))
      (fun j i => TwinNear a t W (4*(K+N)) L h j i (twinReadout D z))} ≤ ε)
    {E : Set Cell.Copies} (he : ReadsPair (fun z => ∃ p q, Spaced D.v a (a+m*t)
      (K*R) H g z.1 z.2 p q) E) :
    (D.μ.prod D.μ).real E ≤ δ + δ + ε + ε := by
  rw [measureReal_def, ← (twin_map D).measure_preimage he.1.nullMeasurableSet]
  refine le_trans (pair_exception D _ _ _ _ ?_)
    (add_le_add (add_le_add (add_le_add hf hf) hu) hh)
  have h₀ := hq (a+m*t)
  have h₁ := ae_all_iff.mpr fun j : ℕ => hq (a+j*t+t)
  have hs := D.support.and (h₀.and h₁)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs,
    Measure.quasiMeasurePreserving_snd.ae hs] with z hz hz'
  intro he' hA hA' hB
  obtain ⟨p, q, hp⟩ := (he.2 (twinReadout D z) hz.1.1 hz'.1.1).mp he'
  exact pair_apply hK hN hfit hg
    ⟨D.cut _ hz.1.1, hz.1.2, not_not.mp hA, fun j _ => hz.2.2 j⟩
    ⟨D.cut _ hz'.1.1, hz'.1.2, not_not.mp hA', fun j _ => hz'.2.2 j⟩
    hz.2.1 hz'.2.1 (not_not.mp hB) hp

end Failures

end TetrominoDeposition.Mix.Interior
