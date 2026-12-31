/-
Le Chen. Proof of L:mix-cost, second part: a bound for the probability of
the failures, uniform over all clocks of one fraction, gives a measurable set of records of
the slab with the same bound. The failures themselves need not be an event of the record. The
lemmas on records that agree on a window follow Mix/Joins/Window (unit C4). Book, Chapter 19,
E:mix-53.
-/
module

public import TetrominoDeposition.Mix.Costs.Glue
public import TetrominoDeposition.Mix.CostTarget
public import TetrominoDeposition.Cell.PhysicalModulusBridge
import TetrominoDeposition.Cell.ElapsedRings
import TetrominoDeposition.Cell.QuietCut
import TetrominoDeposition.Ages.BandCurvature
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.Costs

open Graphical Cell Cell.PhysicalModulus
open Ages (Diagram)

/-- Two records have the same launches at all times of the window [a, b]. -/
def Agree (a b : Time) (z z' : Catalogue) : Prop :=
  ∀ t, a ≤ t → t ≤ b → ∀ i g, fires z.1 z.2 i t g ↔ fires z'.1 z'.2 i t g

lemma Agree.symm {a b : Time} {z z' : Catalogue} (h : Agree a b z z') : Agree a b z' z :=
  fun t h1 h2 i g => (h t h1 h2 i g).symm

lemma Agree.cover {a b : Time} {z z' : Catalogue} (h : Agree a b z z') {t : Time}
    (h1 : a ≤ t) (h2 : t ≤ b) (x : ℤ) : cover z.1 z.2 x t ↔ cover z'.1 z'.2 x t := by
  simp only [Graphical.cover, h t h1 h2]

/-- A route that reads only the window is a route of both records. -/
lemma Agree.route {a b s : Time} {z z' : Catalogue} (h : Agree a b z z') (hs : a ≤ s)
    {w : Set Time} (hw : w ⊆ Icc a b) {x y q : ℤ} {cs : List ℤ}
    (hr : Route z.1 z.2 s x w cs y q) : Route z'.1 z'.2 s x w cs y q := by
  induction hr with
  | stop no => exact .stop fun v hv hc => no v hv ((h.cover (hw hv).1 (hw hv).2 _).2 hc)
  | step hu fire hit last read tail ih =>
    have k := hw hu
    exact .step hu ((h _ k.1 k.2 _ _).1 fire) hit
      (fun v hv hc => last v hv ((h.cover (hw hv).1 (hw hv).2 _).2 hc)) read
      (ih fun v hv => ⟨hs.trans hv.1.le, hv.2.le.trans k.2⟩)

/-- Records with the same slab agree on it, if neither has a launch at the lower end. -/
lemma agree_slab {n n' : Counts} {m m' : Marks} {a b : Time} (hn : regular n)
    (hn' : regular n') (ha : ∀ i, ¬ ring n i a) (ha' : ∀ i, ¬ ring n' i a)
    (h : modSlab n m a b = modSlab n' m' a b) : Agree a b (n, m) (n', m') := by
  have key {k : Counts} (hk : regular k) (l : Marks) {t : Time} (h1 : a < t) (h2 : t ≤ b) (i : ℤ)
      (g : Mark) : fires (modSlab k l a b).1 (modSlab k l a b).2 i (t - a) g ↔ fires k l i t g := by
    have e : a + (t - a) = t := add_tsub_cancel_of_le h1.le
    have r := resume_fire (a := a) (b := (stopped k l b).2) (i := i) (g := g)
      (regular_stopped hk l b) (tsub_pos_of_lt h1)
    rw [e] at r
    exact r.trans (fires_stopped_of_le hk l h2 i g)
  intro t h1 h2 i g
  rcases h1.eq_or_lt with rfl | h1
  · exact ⟨fun k => absurd k.1 (ha i), fun k => absurd k.1 (ha' i)⟩
  · rw [← key hn m h1 h2, ← key hn' m' h1 h2, h]

section Copies

universe v

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- The path is regular and has no launch at the time a. -/
def Calm (a : Time) (ω : S) : Prop := regular (X.N ω) ∧ ∀ i, ¬ ring (X.N ω) i a

lemma calm_ae (a : Time) : ∀ᵐ ω ∂X.law, Calm X a ω := by
  filter_upwards [good_ae X, ae_all_iff.2 fun i => quiet_at X.clocks.1 i a] with ω h1 h2
  exact ⟨h1.1, h2⟩

/-- The middle copy may be any slab of X: the three copies then have this slab. -/
lemma copies_slab (a D : Time) {ω₁ ω ω₂ : S} (h₁ : regular (X.N ω₁)) (h : regular (X.N ω))
    (h₂ : regular (X.N ω₂)) :
    slabAt (copies X a D) a D (ω₁, slabAt X a D ω, ω₂) = slabAt X a D ω := by
  let r := slabAt X a D ω
  let w := glue D r (whole X ω₂)
  let z := glue a (whole X ω₁) w
  have er : r = atCut D (resumeAt a (whole X ω)) := slab_cut (whole X ω) a D
  have mono {n : Counts} (k : regular n) (i : ℤ) : Monotone (n i) := (k i).2.1
  have hr : regular (stopped (X.N ω) (marks (X.B ω)) (a + D)).1 := regular_stopped h _ _
  have r0 (i : ℤ) : r.1 i 0 = 0 := by rw [er]; simp [atCut, stopped, resumeAt]
  have rm (i : ℤ) : Monotone (r.1 i) := fun s t hst =>
    Nat.sub_le_sub_right (mono hr i (add_le_add_right hst a)) _
  have rr (i : ℤ) (t : Time) : ∀ᶠ s in nhdsWithin t (Ioi t), r.1 i s = r.1 i t := by
    have c : Tendsto (fun s : Time => a + s) (nhdsWithin t (Ioi t))
        (nhdsWithin (a + t) (Ioi (a + t))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((continuous_const.add continuous_id).tendsto t).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact add_lt_add_right hs a
    filter_upwards [c.eventually (counts_right hr i (a + t))] with s hs
    exact congrArg (· - (stopped (X.N ω) (marks (X.B ω)) (a + D)).1 i a) hs
  have w0 (i : ℤ) : w.1 i 0 = 0 := by
    change (if (0:Time) ≤ D then r.1 i 0 else _) = 0
    rw [ite_eq_left zero_le, r0]
  have hz : smooth z.1 = z.1 := smooth_self
    (glue_mono (mono h₁) (glue_mono rm (mono h₂)))
    (glue_right w0 (counts_right h₁) (glue_right (fun i => (h₂ i).1) rr (counts_right h₂)))
  have hb : marks (project z.2) = z.2 := by
    have c (p : ℤ × ℕ) : (z.2 p).1 = 19 := by
      have h1 (ω : S) (p : ℤ × ℕ) : ((whole X ω).2 p).1 = 19 := rfl
      have h2 (p : ℤ × ℕ) : (r.2 p).1 = 19 := by
        change (if _ then _ else _ : Mark).1 = 19
        split_ifs <;> rfl
      have h3 (p : ℤ × ℕ) : (w.2 p).1 = 19 := by
        change (if _ then _ else _ : Mark).1 = 19
        split_ifs
        · exact h2 p
        · exact h1 ω₂ _
      change (if _ then _ else _ : Mark).1 = 19
      split_ifs
      · exact h1 ω₁ p
      · exact h3 _
    exact funext fun p => Prod.ext (c p).symm rfl
  change modSlab (smooth z.1) (marks (project z.2)) a (a + D) = r
  rw [hz, hb, slab_cut, resume_glue a _ w0, cut_glue, er, cut_twice]

/-- **Records.** If H is decided by the window (a, a + D] and its failures have probability at most
δ for all clocks of the fraction of X, then a measurable set of records of the slab gives H, and its
complement has probability at most δ. -/
theorem records (a D : Time) {δ : ℝ} (hδ : 0 ≤ δ) (H : Set S)
    (K : Diagram (S × Catalogue × S) → Set (S × Catalogue × S))
    (loc : ∀ Y : Diagram (S × Catalogue × S), Y.α = X.α → ∀ ω p,
      Agree a (a + D) (whole Y p) (whole X ω) → p ∈ K Y → ω ∈ H)
    (bound : ∀ Y : Diagram (S × Catalogue × S), Y.α = X.α → Y.law.real (K Y)ᶜ ≤ δ) :
    ∃ G : Set Catalogue, MeasurableSet G ∧ (∀ᵐ ω ∂X.law, slabAt X a D ω ∈ G → ω ∈ H) ∧
      X.law.real {ω | slabAt X a D ω ∉ G} ≤ δ := by
  let Y := copies X a D
  let μ := X.law.map (slabAt X a D)
  let B : Set Catalogue := {r | ∃ ω, Calm X a ω ∧ slabAt X a D ω = r ∧ ω ∉ H}
  have hB : μ B ≤ ENNReal.ofReal δ := by
    have e : μ B = copyLaw X a D (univ ×ˢ (B ×ˢ univ)) := by
      rw [copyLaw, Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul, mul_one]
    have hb : copyLaw X a D (K Y)ᶜ ≤ ENNReal.ofReal δ :=
      (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ).2 (bound Y rfl)
    rw [e]
    refine le_trans (measure_mono_ae ?_) hb
    have h1 : ∀ᵐ p ∂copyLaw X a D, Calm X a p.1 :=
      Measure.quasiMeasurePreserving_fst.ae (calm_ae X a)
    have h2 : ∀ᵐ p ∂copyLaw X a D, Calm X a p.2.2 :=
      Measure.quasiMeasurePreserving_snd.ae
        (Measure.quasiMeasurePreserving_snd.ae (calm_ae X a))
    filter_upwards [h1, h2, calm_ae Y a] with p k1 k2 k hp hK
    obtain ⟨ω, kω, hr, hH⟩ := hp.2.1
    have hs := copies_slab X a D k1.1 kω.1 k2.1
    rw [hr] at hs
    exact hH (loc Y rfl ω p (agree_slab k.1 kω.1 k.2 kω.2 (hs.trans hr.symm)) hK)
  refine ⟨(toMeasurable μ B)ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, ?_⟩
  · filter_upwards [calm_ae X a] with ω k hω
    by_contra hH
    exact hω (subset_toMeasurable μ B ⟨ω, k, rfl, hH⟩)
  · have e : X.law {ω | slabAt X a D ω ∉ (toMeasurable μ B)ᶜ} = μ B := by
      rw [← measure_toMeasurable (μ := μ) B]
      simp only [mem_compl_iff, not_not]
      exact (Measure.map_apply (slabAt_meas X a D) (measurableSet_toMeasurable _ _)).symm
    rw [measureReal_def, e]
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ).1 hB

end Copies

section Local

variable {S S' : Type*} [MeasurableSpace S] [MeasurableSpace S'] {X : Diagram S} {Y : Diagram S'}

lemma physical_same (hα : Y.α = X.α) (s : ℝ) : Y.physical s = X.physical s := by
  simp only [Diagram.physical, hα]

lemma cost_same (hα : Y.α = X.α) (h : ℝ) (q : ℤ) : pathCost Y h q = pathCost X h q := by
  simp only [pathCost, Diagram.speed_same Y X hα, Diagram.d, Diagram.drift, hα]

/-- A piece between two ages of the window is one of both records. -/
lemma piece_local (hα : Y.α = X.α) {ω : S} {ω' : S'} {a b : Time}
    (h : Agree a b (whole Y ω') (whole X ω)) {r f : ℝ} (hr : a ≤ X.physical r)
    (hf : X.physical f ≤ b) {w : Set Time} (hw : Between X r f w) {x y q : ℤ} {V : Set ℤ} :
    pieceOn X r w x y q V ω ↔ pieceOn Y r w x y q V ω' := by
  have k : w ⊆ Icc a b := hw.2.trans (Icc_subset_Icc hr hf)
  unfold pieceOn
  rw [physical_same hα]
  constructor
  · rintro ⟨z, m, l, U, W, ⟨cs, r1, u1⟩, ⟨ds, r2, u2⟩, hq⟩
    exact ⟨z, m, l, U, W, ⟨cs, h.symm.route hr (inter_subset_left.trans k) r1, u1⟩,
      ⟨ds, h.symm.route hr (inter_subset_left.trans k) r2, u2⟩, hq⟩
  · rintro ⟨z, m, l, U, W, ⟨cs, r1, u1⟩, ⟨ds, r2, u2⟩, hq⟩
    exact ⟨z, m, l, U, W, ⟨cs, h.route hr (inter_subset_left.trans k) r1, u1⟩,
      ⟨ds, h.route hr (inter_subset_left.trans k) r2, u2⟩, hq⟩

lemma between_same (hα : Y.α = X.α) (r f : ℝ) (w : Set Time) :
    Between Y r f w ↔ Between X r f w := by
  simp only [Between, physical_same hα]

/-- The bounds of E:mix-53 are decided by the slab. -/
lemma costs_local (hα : Y.α = X.α) {ω : S} {ω' : S'} {e T : ℝ}
    (h : Agree (X.physical e) (X.physical (e + T)) (whole Y ω') (whole X ω)) {A : ℝ → ℝ}
    {t₀ qs lam ε C : ℝ} {p : ℕ} {u z : ℝ} (hY : ω' ∈ costsHold Y A t₀ qs lam ε C p e T u z) :
    ω ∈ costsHold X A t₀ qs lam ε C p e T u z := by
  have m {s r : ℝ} (k : s ≤ r) : X.physical s ≤ X.physical r :=
    Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right k X.pos.le)
  intro r f x y her hrf hf
  obtain ⟨h1, h2⟩ := hY r f x y her hrf hf
  have v := Diagram.speed_same Y X hα
  refine ⟨fun w hw q V hp => ?_, fun k1 k2 w l1 l2 => ?_⟩
  · have := h1 w ((between_same hα r f w).2 hw) q V ((piece_local hα h (m her) (m hf) hw).1 hp)
    rw [cost_same hα] at this
    simpa only [cutDual, v] using this
  · have hw : Between X r f w := ⟨l1, l2⟩
    have hw' := (between_same hα r f w).2 hw
    obtain ⟨q, V, hp, hq⟩ := h2 k1 k2 w hw'.1 hw'.2
    refine ⟨q, V, (piece_local hα h (m her) (m hf) hw).2 hp, ?_⟩
    have e1 : Y.d = X.d := by simp only [Diagram.d, hα]
    have e2 : Y.drift = X.drift := by simp only [Diagram.drift, hα, e1]
    simpa only [v, e1, e2] using hq

end Local

section Reduce

universe v

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- A bound for the failures of E:mix-53, uniform over the clocks of one fraction, gives the
measurable set of records that L:mix-cost asks for. -/
theorem costs_records (A : ℝ → ℝ) (t₀ qs lam ε C : ℝ) (p : ℕ) {e T δ : ℝ} (u z : ℝ) (hT : 0 ≤ T)
    (hδ : 0 ≤ δ) (bound : ∀ Y : Diagram (S × Catalogue × S), Y.α = X.α →
      Y.law.real (costsHold Y A t₀ qs lam ε C p e T u z)ᶜ ≤ δ) :
    ∃ G : Set (Counts × Marks), MeasurableSet G ∧
      (∀ᵐ ω ∂X.law, modSlab (X.N ω) (marks (X.B ω)) (X.physical e) (X.physical (e + T)) ∈ G →
        ω ∈ costsHold X A t₀ qs lam ε C p e T u z) ∧
      X.law.real {ω | modSlab (X.N ω) (marks (X.B ω)) (X.physical e) (X.physical (e + T)) ∉ G}
        ≤ δ := by
  have k : X.physical e ≤ X.physical (e + T) :=
    Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right (by linarith) X.pos.le)
  have h := records X (X.physical e) (X.physical (e + T) - X.physical e) hδ
    (costsHold X A t₀ qs lam ε C p e T u z) (fun Y => costsHold Y A t₀ qs lam ε C p e T u z)
  unfold slabAt at h
  rw [add_tsub_cancel_of_le k] at h
  exact h (fun Y hα ω p ha hY => costs_local hα ha hY) bound

end Reduce

end TetrominoDeposition.Mix.Costs
