/-
Le Chen. T:goe-flat, step 3: the law of the rewards is invariant under real shifts
of time, integer shifts of the sites and the reflection of the sites, so the law of the field
is invariant under shifts and reflection. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.CandidateTarget
public import TetrominoDeposition.Goe.CandidateRewards
public import TetrominoDeposition.Goe.CompactRead
public import TetrominoDeposition.Shells.GainMove
public import TetrominoDeposition.Shells.GainLaw
import TetrominoDeposition.Shells.LineInput.Closure
import TetrominoDeposition.Shells.AxisShift.Closure
import TetrominoDeposition.Goe.ConstantsProfile

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Goe

open Cell (AxisZ)
open Shells (before Launch RegularAxis Endpoints)
open Shells.Diameter (Script readSet readHistory readHistory_iff panel)
open Shells.SelectedInputs (scriptReward reward_read)
open Shells.GainLaw
open Shells.GainMove

/-! ### The reader depends on the set of rewards only -/

lemma pairReader_rewards {X : AxisZ} (hX : RegularAxis X) (s t : ℝ) (i j : ℤ) :
    pairReader (before (-t)) (before (-s)) j i X =
      (⨆ r ∈ cutRewards X s t i j, (r : EReal)).toReal := by
  rw [pairReader]
  congr 1
  refine le_antisymm (iSup_le fun σ => ?_) (iSup₂_le ?_)
  · by_cases h : (σ.1 = j ∧ scriptFinish σ = i) ∧ X ∈ readSet (before (-t)) (before (-s)) σ
    · rw [pairValue, ite_eq_left h]
      refine le_iSup₂_of_le (scriptReward σ : ℝ) ⟨readHistory (before (-t)) (before (-s)) σ X,
        ⟨(readHistory_iff hX).2 ⟨σ, h.2, rfl⟩, h.1.1, (finish_read hX h.2).trans h.1.2⟩, ?_⟩ le_rfl
      change ((readHistory _ _ σ X).reward : ℝ) = _
      rw [reward_read]
    · rw [pairValue, ite_eq_right h]
      exact bot_le
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨σ, hσ, rfl⟩ := (readHistory_iff hX).1 hp.1
    refine le_iSup_of_le σ ?_
    rw [pairValue, ite_eq_left ⟨⟨hp.2.1, (finish_read hX hσ).symm.trans hp.2.2⟩, hσ⟩]
    change (((readHistory _ _ σ X).reward : ℝ) : EReal) ≤ _
    rw [reward_read]

lemma pairReader_congr {X Y : AxisZ} (hX : RegularAxis X) (hY : RegularAxis Y) {s t s' t' : ℝ}
    {i j i' j' : ℤ} (h : cutRewards X s t i j = cutRewards Y s' t' i' j') :
    pairReader (before (-t)) (before (-s)) j i X =
      pairReader (before (-t')) (before (-s')) j' i' Y := by
  rw [pairReader_rewards hX, pairReader_rewards hY, h]

/-! ### Moving the paths -/

/-- Rewards after a change of time and sites. -/
lemma rewards_subset {X Y : AxisZ} {e : ℤˣ} {d : ℤ} {s t s' t' : ℝ} (hl : t - s = t' - s')
    (h : ∀ u ∈ Ico 0 (t - s), ∀ z, Launch X (-t + u) z ↔ Launch Y (-t' + u) (tagAt e d z))
    (i j : ℤ) : cutRewards X s t i j ⊆ cutRewards Y s' t' (siteAt e d i) (siteAt e d j) := by
  rintro _ ⟨p, ⟨hp, h1, h2⟩, rfl⟩
  have e1 : -t + (t - s) = -s := by ring
  have e2 : -t' + (t - s) = -s' := by rw [hl]; ring
  have hp' : panel (-t) (t - s) X p := by rw [panel, e1]; exact hp
  have q := put_panel h hp'
  rw [panel, e2] at q
  refine ⟨put (-t' - -t) e d p, ⟨q, ?_, ?_⟩, ?_⟩
  · rw [← h1]; rfl
  · rw [put_finish, h2]
  · change ((put _ e d p).reward : ℝ) = p.reward
    rw [put_reward (tagged hp.1)]

lemma rewards_moved {X Y : AxisZ} {e : ℤˣ} {d : ℤ} {s t s' t' : ℝ} (hl : t - s = t' - s')
    (h : ∀ u ∈ Ico 0 (t - s), ∀ z, Launch X (-t + u) z ↔ Launch Y (-t' + u) (tagAt e d z))
    (i j : ℤ) : cutRewards X s t i j = cutRewards Y s' t' (siteAt e d i) (siteAt e d j) := by
  refine (rewards_subset hl h i j).antisymm ?_
  have back := rewards_subset (X := Y) (Y := X) (e := e) (d := -(e * d)) hl.symm (fun u hu z => by
    rw [h u (hl ▸ hu)]
    simp [tagAt, site_undo]) (siteAt e d i) (siteAt e d j)
  rwa [site_undo', site_undo'] at back

/-- Launches that agree in the slab give the same rewards. -/
lemma rewards_local {X Y : AxisZ} {s t : ℝ}
    (h : ∀ u ∈ Icc (-t) (-s), ∀ z, Launch X u z ↔ Launch Y u z) (i j : ℤ) :
    cutRewards X s t i j = cutRewards Y s t i j := by
  have := rewards_moved (X := X) (Y := Y) (e := 1) (d := 0) (s := s) (t := t) rfl (fun u hu z => by
    rw [h _ ⟨by linarith [hu.1], by linarith [hu.2]⟩]
    simp [tagAt, siteAt]) i j
  simpa [siteAt] using this

/-- Rewards of a shifted axis. -/
lemma rewards_shifted {X Y : AxisZ} {r : ℝ} {d : ℤ}
    (h : ∀ (t : ℝ) (i : ℤ) (e : Bool), Launch Y t (i, e) ↔ Launch X (t + -r) (i + d, e))
    (s t : ℝ) (i j : ℤ) :
    cutRewards Y s t i j = cutRewards X (s + r) (t + r) (i + d) (j + d) := by
  have := rewards_moved (X := Y) (Y := X) (e := 1) (d := d) (s := s) (t := t) (s' := s + r)
    (t' := t + r) (by ring) (fun u _ z => by
      rw [show -(t + r) + u = -t + u + -r by ring]
      have := h (-t + u) z.1 z.2
      simpa [tagAt, siteAt] using this) i j
  simpa [siteAt] using this

/-- Rewards of a reflected axis. -/
lemma rewards_mirror (X : AxisZ) (s t : ℝ) (i j : ℤ) :
    cutRewards (Shells.GainLaw.mirror X) s t i j = cutRewards X s t (-i) (-j) := by
  have h : ∀ t : ℝ, ∀ z : Cell.Tag, Launch (Shells.GainLaw.mirror X) t z ↔
      Launch X t (-z.1, z.2) := by
    intro t z
    unfold Launch Shells.GainLaw.mirror
    split <;> rfl
  have := rewards_moved (X := Shells.GainLaw.mirror X) (Y := X) (e := -1) (d := 0) (s := s)
    (t := t) (s' := s) (t' := t) rfl (fun u _ z => by
      rw [h]
      simp [tagAt, siteAt]) i j
  simpa [siteAt] using this

/-! ### The law of the rewards -/

variable {T Ω : Type} [MeasurableSpace T] [MeasurableSpace Ω] {μ : Measure T}
  [IsProbabilityMeasure μ] {α : unitInterval} {N : T → ℤ → ℝ≥0 → ℕ} {A : T → ℤ × ℕ → Bool}

/-- The reader at finitely many pairs. -/
def readers {ι : Type} (s t : ι → ℝ) (i j : ι → ℤ) (X : AxisZ) (k : ι) : ℝ :=
  pairReader (before (-(t k))) (before (-(s k))) (j k) (i k) X

lemma readers_measurable {ι : Type} (s t : ι → ℝ) (i j : ι → ℤ) : Measurable (readers s t i j) :=
  measurable_pi_iff.2 fun _ => pairReader_meas _ _ _ _

lemma readers_ae (hα : 0 < (α : ℝ)) (hm : MarkedClocks α μ N A) {ι : Type} (s t : ι → ℝ)
    (i j : ι → ℤ) : ∀ᵐ w ∂μ.prod μ, readers s t i j (wholeAxis N A w) =
      fun k => cutReward (wholeAxis N A w) (s k) (t k) (i k) (j k) := by
  filter_upwards [Shells.lineInput.2.2 α hα T μ N A hm] with w h
  exact funext fun k => pairReader_eq h.1 h.2 _ _ _ _

/-- Real shifts of time and integer shifts of the sites. -/
theorem rewards_shift (hα : 0 < (α : ℝ)) (hm : MarkedClocks α μ N A) {ι : Type} [Finite ι]
    (s t : ι → ℝ) (i j : ι → ℤ) (r : ℝ) (d : ℤ) :
    IdentDistrib (fun w k => cutReward (wholeAxis N A w) (s k) (t k) (i k) (j k))
      (fun w k => cutReward (wholeAxis N A w) (s k + r) (t k + r) (i k + d) (j k + d))
      (μ.prod μ) (μ.prod μ) := by
  obtain ⟨C, -, hC, hl⟩ := Shells.axisShift.{0}
  obtain ⟨hp, hL⟩ := hl α T μ N A hm (-r) d
  have mh := Cell.stored_meas hm
  have mX : Measurable (wholeAxis N A) := axis_meas hm
  have law : (μ.prod μ).map (wholeAxis N A) =
      (μ.map (Cell.stored N A)).prod (μ.map (Cell.stored N A)) :=
    (Measure.map_prod_map μ μ mh mh).symm
  rw [← law] at hp
  have mV := readers_measurable s t i j
  have e1 := readers_ae hα hm s t i j
  have e2 := readers_ae hα hm (fun k => s k + r) (fun k => t k + r) (fun k => i k + d)
    fun k => j k + d
  have e3 : (fun w k => cutReward (wholeAxis N A w) (s k + r) (t k + r) (i k + d) (j k + d))
      =ᵐ[μ.prod μ] fun w => readers s t i j (C (-r) d (wholeAxis N A w)) := by
    filter_upwards [e2, Shells.lineInput.2.2 α hα T μ N A hm, hL] with w h2 hw hL
    rw [← h2]
    funext k
    exact (pairReader_congr (hC (-r) d _ hw.1).1 hw.1 (rewards_shifted hL _ _ _ _)).symm
  have m1 : AEMeasurable (fun w => readers s t i j (C (-r) d (wholeAxis N A w))) (μ.prod μ) :=
    (mV.comp (hp.measurable.comp mX)).aemeasurable
  refine ⟨(mV.comp mX).aemeasurable.congr e1, m1.congr e3.symm, ?_⟩
  rw [Measure.map_congr e3, ← Measure.map_congr e1]
  change Measure.map (readers s t i j ∘ wholeAxis N A) _ =
    Measure.map (readers s t i j ∘ (C (-r) d ∘ wholeAxis N A)) _
  rw [← Measure.map_map mV mX, ← Measure.map_map mV (hp.measurable.comp mX),
    ← Measure.map_map hp.measurable mX, hp.map_eq]

/-- The reflection of the sites. -/
theorem rewards_reflect (hα : 0 < (α : ℝ)) (hm : MarkedClocks α μ N A) {ι : Type} [Finite ι]
    (s t : ι → ℝ) (i j : ι → ℤ) :
    IdentDistrib (fun w k => cutReward (wholeAxis N A w) (s k) (t k) (i k) (j k))
      (fun w k => cutReward (wholeAxis N A w) (s k) (t k) (-i k) (-j k)) (μ.prod μ) (μ.prod μ) := by
  have hm' := Cell.reflect_inputs hm
  set N' := Cell.reflectCounts ∘ N
  set A' := Cell.reflectBits ∘ A
  have mh := Cell.stored_meas hm
  have mh' := Cell.stored_meas hm'
  have mX : Measurable (wholeAxis N A) := axis_meas hm
  have mX' : Measurable (wholeAxis N' A') := axis_meas hm'
  have law : (μ.prod μ).map (wholeAxis N' A') = (μ.prod μ).map (wholeAxis N A) := by
    have h : μ.map (Cell.stored N' A') = μ.map (Cell.stored N A) := stored_law hm' hm
    rw [wholeAxis, wholeAxis, ← Measure.map_prod_map μ μ mh' mh', ← Measure.map_prod_map μ μ mh mh,
      h]
  have mV := readers_measurable s t i j
  have e1 := readers_ae hα hm s t i j
  have e3 : (fun w k => cutReward (wholeAxis N A w) (s k) (t k) (-i k) (-j k))
      =ᵐ[μ.prod μ] fun w => readers s t i j (wholeAxis N' A' w) := by
    filter_upwards [readers_ae hα hm s t (fun k => -i k) fun k => -j k,
      Shells.lineInput.2.2 α hα T μ N A hm, Shells.lineInput.2.2 α hα T μ N' A' hm']
      with w h2 hw hw'
    rw [← h2]
    funext k
    exact (pairReader_congr hw'.1 hw.1 (rewards_mirror (wholeAxis N A w) _ _ _ _)).symm
  refine ⟨(mV.comp mX).aemeasurable.congr e1, (mV.comp mX').aemeasurable.congr e3.symm, ?_⟩
  rw [Measure.map_congr e3, ← Measure.map_congr e1]
  change Measure.map (readers s t i j ∘ wholeAxis N A) _ =
    Measure.map (readers s t i j ∘ wholeAxis N' A') _
  rw [← Measure.map_map mV mX, ← Measure.map_map mV mX', law]

/-! ### The law of the field -/

variable {c : ℝ} {n : ℕ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {K : Ω → Field}

/-- Centre and divide. -/
lemma centre_measurable {ι : Type} (c n : ℝ) (l : ι → ℝ) :
    Measurable fun (v : ι → ℝ) k => (v k - c * n * l k) / n ^ (1 / 3 : ℝ) :=
  measurable_pi_iff.2 fun k => ((measurable_pi_apply k).sub_const _).div_const _

/-- **Shifts.** -/
theorem field_translation (hα : 0 < (α : ℝ)) (hm : MarkedClocks α μ N A)
    (hl : Tendsto n atTop atTop) (H : LatticeLimit μ N A c n P K) (mK : Measurable K)
    (off : ∀ ω s x t y, t ≤ s → K ω s x t y = 0) (a b : ℝ) :
    IdentDistrib (fun ω s x t y => K ω (s + a) (x + b) (t + a) (y + b)) K P P := by
  refine ident_of_values ?_ mK (fun ω s x t y h => off _ _ _ _ _ (by linarith)) off fun I hI => ?_
  · exact measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun t =>
      measurable_pi_iff.2 fun y =>
        (value_measurable ![s + a, x + b, t + a, y + b]).comp mK
  let site (m : ℕ) (x : ℝ) : ℤ := ⌊n m ^ (2 / 3 : ℝ) * x⌋
  have h1 := rewards_limit hα hm H (ι := I) (s := fun z => z.1 0) (t := fun z => z.1 2)
    (x := fun z => z.1 1) (y := fun z => z.1 3) (fun z => hI z z.2)
    (a := fun m z => site m (z.1 1)) (b := fun m z => site m (z.1 3))
    (fun z => floor_site hl _) fun z => floor_site hl _
  have add (x : ℝ) : Tendsto (fun m => ((site m x + site m b : ℤ) : ℝ) / n m ^ (2 / 3 : ℝ)) atTop
      (𝓝 (x + b)) := by
    refine ((floor_site hl x).add (floor_site hl b)).congr fun m => ?_
    push_cast
    rw [add_div]
  have h2 := rewards_limit hα hm H (ι := I) (s := fun z => z.1 0 + a) (t := fun z => z.1 2 + a)
    (x := fun z => z.1 1 + b) (y := fun z => z.1 3 + b)
    (fun z => by have := hI z z.2; linarith)
    (a := fun m z => site m (z.1 1) + site m b) (b := fun m z => site m (z.1 3) + site m b)
    (fun z => add _) fun z => add _
  refine (tendstoInDistribution_unique _ h1 (tendsto_law_congr h2 fun m => ?_)).symm
  have := (rewards_shift hα hm (fun z : I => n m * z.1 0) (fun z => n m * z.1 2)
    (fun z => site m (z.1 1)) (fun z => site m (z.1 3)) (n m * a) (site m b)).comp
      (centre_measurable c (n m) fun z => z.1 2 - z.1 0)
  convert! this.symm using 1
  funext w z
  simp only [Function.comp, rescaledReward]
  rw [mul_add, mul_add, add_sub_add_right_eq_sub]

/-- **Reflection.** -/
theorem field_reflection (hα : 0 < (α : ℝ)) (hm : MarkedClocks α μ N A)
    (hl : Tendsto n atTop atTop) (H : LatticeLimit μ N A c n P K) (mK : Measurable K)
    (off : ∀ ω s x t y, t ≤ s → K ω s x t y = 0) :
    IdentDistrib (fun ω s x t y => K ω s (-x) t (-y)) K P P := by
  refine ident_of_values ?_ mK (fun ω s x t y h => off _ _ _ _ _ h) off fun I hI => ?_
  · exact measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun t =>
      measurable_pi_iff.2 fun y => (value_measurable ![s, -x, t, -y]).comp mK
  let site (m : ℕ) (x : ℝ) : ℤ := ⌊n m ^ (2 / 3 : ℝ) * x⌋
  have h1 := rewards_limit hα hm H (ι := I) (s := fun z => z.1 0) (t := fun z => z.1 2)
    (x := fun z => z.1 1) (y := fun z => z.1 3) (fun z => hI z z.2)
    (a := fun m z => site m (z.1 1)) (b := fun m z => site m (z.1 3))
    (fun z => floor_site hl _) fun z => floor_site hl _
  have neg (x : ℝ) : Tendsto (fun m => ((-site m x : ℤ) : ℝ) / n m ^ (2 / 3 : ℝ)) atTop
      (𝓝 (-x)) := by
    refine (floor_site hl x).neg.congr fun m => ?_
    push_cast
    rw [neg_div]
  have h2 := rewards_limit hα hm H (ι := I) (s := fun z => z.1 0) (t := fun z => z.1 2)
    (x := fun z => -z.1 1) (y := fun z => -z.1 3) (fun z => hI z z.2)
    (a := fun m z => -site m (z.1 1)) (b := fun m z => -site m (z.1 3))
    (fun z => neg _) fun z => neg _
  refine (tendstoInDistribution_unique _ h1 (tendsto_law_congr h2 fun m => ?_)).symm
  exact ((rewards_reflect hα hm (fun z : I => n m * z.1 0) (fun z => n m * z.1 2)
    (fun z => site m (z.1 1)) fun z => site m (z.1 3)).comp
      (centre_measurable c (n m) fun z => z.1 2 - z.1 0)).symm

end TetrominoDeposition.Goe
