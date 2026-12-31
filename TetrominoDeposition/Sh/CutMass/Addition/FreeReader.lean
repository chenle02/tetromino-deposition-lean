/-
Le Chen. A2, Chapter 20. A local reader and association in finite boxes. Adapted from
Shells/Free/Tail{Script,Value,Candidate,Local,Boxes,Law,Proof} for the square reward.
-/
module

public import TetrominoDeposition.Sh.CutMass.Addition.FreeWords

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Addition

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Free (Between bin anchor cuts cuts_countable)

open Diameter (Region ClockLaw Script readHistory readHistory_iff readHistory_valid)
open Interior (scriptBand cyl_confines_iff cyl_persist time_mono)
open Shells.Free.Tail (passes passes_meas box box_finite box_mono in_box)

namespace Tail

variable {S : Scales} {v rate a s : ℝ} {z i j : ℤ} {X : AxisZ} {t : ℝ≥0∞}
  {μ : Measure AxisZ} {F : Set AxisZ}

/-- The tags and stamps do not affect the length of a script. -/
lemma script_weight (S : Scales) (v rate s l u : ℝ) (k : Script) :
    Measurable (fun X => weight S v rate s (scriptBand l u k X)) := by
  simp only [weight, gain, Anchor.pay, scriptBand, readHistory, List.length_map]
  exact measurable_const

def clipped (S : Scales) (v rate a s : ℝ) (z i j : ℤ) (J : Set ℤ) (X : AxisZ) : ℝ≥0∞ :=
  ⨆ l : cuts a s, ⨆ u : cuts a s, ⨆ k : Script,
    (passes S s z i j J l u k).indicator
      (fun Y => weight S v rate s (scriptBand l u k Y)) X

lemma clipped_meas (S : Scales) (v rate a s : ℝ) (z i j : ℤ) (J : Set ℤ) :
    Measurable (clipped S v rate a s z i j J) := by
  let : Countable (cuts a s) := (cuts_countable a s).to_subtype
  unfold clipped
  exact Measurable.iSup fun l => Measurable.iSup fun u => Measurable.iSup fun k =>
    (script_weight S v rate s l u k).indicator (passes_meas S s z i j J l u k)

variable {J K : Set ℤ}

lemma lt_clipped :
    t < clipped S v rate a s z i j J X ↔
    ∃ l u : cuts a s, ∃ k, X ∈ passes S s z i j J l u k ∧
      t < weight S v rate s (scriptBand l u k X) := by
  simp only [clipped,lt_iSup_iff]
  constructor
  · rintro ⟨l,u,k,hk⟩
    by_cases h : X ∈ passes S s z i j J l u k
    · rw [indicator_of_mem h] at hk
      exact ⟨l,u,k,h,hk⟩
    rw [indicator_of_notMem h] at hk
    exact (not_lt_of_ge bot_le hk).elim
  · rintro ⟨l,u,k,h,hk⟩
    exact ⟨l,u,k,by rw [indicator_of_mem h]; exact hk⟩

lemma lt_clipped_mono (h : J ⊆ K) (ht : t < clipped S v rate a s z i j J X) :
    t < clipped S v rate a s z i j K X := by
  obtain ⟨l,u,k,⟨hlu,hk,hi,hj,hp⟩,hw⟩ := lt_clipped.mp ht
  exact lt_clipped.mpr ⟨l,u,k,⟨hlu,hk,hi,hj,fun r hr => h (hp r hr)⟩,hw⟩

lemma clipped_iff (hx : RegularAxis X) :
    t < clipped S v rate a s z i j J X ↔
    ∃ p, Free.Candidate S a s z i j X p ∧ p.Confined none J ∧ t < weight S v rate s p := by
  rw [lt_clipped]
  constructor
  · rintro ⟨l,u,k,⟨hlu,hk,hi,hj,hp⟩,hw⟩
    have ha := readHistory_valid hx hk
    refine ⟨scriptBand l u k X,⟨?_,l,l.2,u,u.2,hlu,rfl,rfl⟩,
      (cyl_confines_iff hx ha).mpr hp,hw⟩
    exact ⟨ha.1,Selected.before_mono l.2.1.1,Selected.after_mono u.2.1.2,hi,hj⟩
  · rintro ⟨p,⟨⟨hp,_,_,hi,hj⟩,l,hl,u,hu,hlu,hf,he⟩,hpJ,hw⟩
    have ha : p.Across X none (before l) (after u) := ⟨hp,hf,he⟩
    have hprobe := (cyl_confines_iff hx ha).mp hpJ
    obtain ⟨k,hk,rfl⟩ := (readHistory_iff hx).mp ha
    exact ⟨⟨l,hl⟩,⟨u,hu⟩,k,⟨hlu,hk,hi,hj,hprobe⟩,hw⟩

variable {Y : AxisZ}

lemma clipped_persist (hx : RegularAxis X) (hy : RegularAxis Y)
    (he : ∀ t ∈ Icc a (a+s), ∀ u : Cell.Tag, u.1 ∈ J →
      (Launch X t u ↔ Launch Y t u)) :
    clipped S v rate a s z i j J X ≤ clipped S v rate a s z i j J Y := by
  apply le_of_not_gt
  intro ht
  obtain ⟨p,⟨⟨hp,hf,hl,hi,hj⟩,hcuts⟩,hJ,hw⟩ := (clipped_iff hx).mp ht
  have hy' : p.Across Y none p.first p.last := by
    apply cyl_persist (show p.Across X none p.first p.last from ⟨hp,rfl,rfl⟩) hJ
    intro t ht
    exact he t ⟨(time_mono hf).trans ht.1,ht.2.trans (time_mono hl)⟩
  exact (lt_irrefl _ ((clipped_iff hy).mpr
    ⟨p,⟨⟨hy'.1,hf,hl,hi,hj⟩,hcuts⟩,hJ,hw⟩))

lemma clipped_local (S : Scales) (v rate a s : ℝ) (z i j : ℤ) (J : Set ℤ) :
    (Region.mk a (a+s) J).Local (clipped S v rate a s z i j J) := by
  intro X Y hx hy he
  exact le_antisymm (clipped_persist hx hy he)
    (clipped_persist hy hx (fun t ht u hu => (he t ht u hu).symm))

lemma clipped_increasing (hc : ∀ X, RegularAxis X → Cutting X)
    (hr : 0 < rate) (hb : 0 < S.B s) (v a : ℝ) (z i j : ℤ) (J : Set ℤ)
    (t : ℝ≥0∞) (D : Region) :
    D.Increasing {X | t < clipped S v rate a s z i j J X} := by
  intro X Y hx hy u _ b _ hu hnew ht
  obtain ⟨p,⟨⟨hp,hf,hl,hi,hj⟩,l,hl',r,hr',hlt,h₁,h₂⟩,hJ,hw⟩ := (clipped_iff hx).mp ht
  have h : p.Across X none p.first p.last := ⟨hp,rfl,rfl⟩
  obtain ⟨q,hq,he,hg,_,hs⟩ := Selected.stay_insert (hc X hx) (hc Y hy) hu hnew h
  refine (clipped_iff hy).mpr ⟨q,⟨⟨hq.1,hf.trans_eq hq.2.1.symm,hq.2.2.trans_le hl,
    he.symm ▸ hi,hg.symm ▸ hj⟩,l,hl',r,hr',hlt,hq.2.1.trans h₁,hq.2.2.trans h₂⟩,?_,?_⟩
  · intro c hq'
    have hp' : p.On none c := ⟨hq'.1,by rw [← hq.2.1,← hq.2.2]; exact hq'.2⟩
    rw [hs c hp'.1 hp'.2]
    exact hJ c hp'
  · refine hw.trans_le (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hb.le) hr.le)))
    rw [gain,gain,hq.2.1,hq.2.2]
    exact sub_le_sub (pay_mono hp hq.1 hq.2.1.le hq.2.2.ge
      (fun c hc => hs c hc.1 hc.2) (fun s b h => (hnew s b).mpr (.inl h))) le_rfl

lemma exhaust (hx : RegularAxis X) :
    t < clipped S v rate a s z i j univ X ↔
    ∃ n, t < clipped S v rate a s z i j (box n) X := by
  constructor
  · intro ht
    obtain ⟨p,hp,_,hw⟩ := (clipped_iff hx).mp ht
    obtain ⟨n,hJ⟩ := in_box p
    exact ⟨n,(clipped_iff hx).mpr ⟨p,hp,hJ,hw⟩⟩
  · rintro ⟨n,hn⟩
    exact lt_clipped_mono (subset_univ _) hn

lemma clipped_value (hx : RegularAxis X) (hc : Cutting X) (hv : 0 ≤ v)
    (hr : 0 < rate) (hs : 0 < s) (hb : 0 < S.B s) (a : ℝ) (z i j : ℤ) :
    clipped S v rate a s z i j univ X = value S v rate a s z i j X := by
  apply le_antisymm <;> apply le_of_not_gt <;> intro ht
  · obtain ⟨p,hp,_,hw⟩ := (clipped_iff hx).mp ht
    apply lt_irrefl (value S v rate a s z i j X)
    exact lt_iSup_iff.mpr ⟨p,lt_iSup_iff.mpr ⟨hp.1,hw⟩⟩
  · obtain ⟨p,hp,hw⟩ := candidate_approx hx hc hv hr hs hb ht
    exact lt_irrefl _ ((clipped_iff hx).mpr ⟨p,hp,fun _ _ => mem_univ _,hw⟩)

lemma boxed [IsProbabilityMeasure μ] (hc : ∀ X, RegularAxis X → Cutting X)
    (hclock : ClockLaw μ) (hr : 0 < rate) (hs : 0 < s) (hb : 0 < S.B s)
    (v a : ℝ) (z i j : ℤ) (hF : MeasurableSet F) (hinc : ∀ D : Region, D.Increasing F)
    (t : ℝ≥0∞) (n : ℕ) :
    μ {X | t < clipped S v rate a s z i j (box n) X} * μ F ≤
      μ ({X | t < clipped S v rate a s z i j (box n) X} ∩ F) := by
  let D := Region.mk a (a+s) (box n)
  let E := {X | t < clipped S v rate a s z i j (box n) X}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (clipped_meas ..)
  have hl : D.Local (fun X => X ∈ E) := by
    intro X Y hx hy he
    exact congrArg (fun w => t < w) (clipped_local S v rate a s z i j (box n) X Y hx hy he)
  have hi := clipped_increasing hc hr hb v a z i j (box n) t D
  have h := hclock.association D (lt_add_of_pos_right a hs) (box_finite n)
    E F hE hF hl hi (hinc D)
  have h' := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul measureReal_nonneg,ofReal_measureReal,ofReal_measureReal,
    ofReal_measureReal] at h'
  exact h'

lemma measure_exhaust {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → AxisZ}
    (hf : MeasurePreserving f P μ) (hg : ∀ᵐ ω ∂P, RegularAxis (f ω))
    (S : Scales) (v rate a s : ℝ) (z i j : ℤ) (t : ℝ≥0∞) :
    μ {X | t < clipped S v rate a s z i j univ X} =
      ⨆ n : ℕ, μ {X | t < clipped S v rate a s z i j (box n) X} := by
  let E := fun n => {X | t < clipped S v rate a s z i j (box n) X}
  have hm : Monotone E := fun _ _ h _ hh => lt_clipped_mono (box_mono h) hh
  have hu : MeasurableSet (⋃ n, E n) :=
    MeasurableSet.iUnion fun _ => measurableSet_lt measurable_const (clipped_meas ..)
  have ht := measurableSet_lt (measurable_const (a := t))
    (clipped_meas S v rate a s z i j univ)
  refine Eq.trans ?_ (hm.measure_iUnion (μ := μ))
  rw [← hf.measure_preimage ht.nullMeasurableSet,← hf.measure_preimage hu.nullMeasurableSet]
  apply measure_congr
  filter_upwards [hg] with ω hx
  change t < clipped S v rate a s z i j univ (f ω) ↔ f ω ∈ ⋃ n, E n
  rw [mem_iUnion]
  exact exhaust hx

end Tail

open Tail (clipped clipped_meas clipped_local clipped_value measure_exhaust boxed lt_clipped_mono)

/-- No locality is needed of the second event. The first is exhausted
by tests for success in finite boxes before using the clock law. -/
lemma tails {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure AxisZ} {f : Ω → AxisZ} {S : Scales} {v rate s : ℝ}
    (hf : MeasurePreserving f P μ) (hg : ∀ᵐ ω ∂P, RegularAxis (f ω))
    (hc : ∀ X, RegularAxis X → Cutting X) (hclock : ClockLaw μ)
    (hv : 0 ≤ v) (hr : 0 < rate) (hs : 0 < s) (hb : 0 < S.B s)
    (a : ℝ) (z i j : ℤ) :
    ∃ V : AxisZ → ℝ≥0∞, Measurable V ∧ (Region.mk a (a+s) univ).Local V ∧
      (∀ X, RegularAxis X → V X = value S v rate a s z i j X) ∧
      ∀ F : Set AxisZ, MeasurableSet F → (∀ D : Region, D.Increasing F) →
      ∀ t : ℝ≥0∞, μ {X | t < V X} * μ F ≤ μ ({X | t < V X} ∩ F) := by
  have : IsProbabilityMeasure μ :=
    hf.map_eq ▸ (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).mpr inferInstance
  refine ⟨clipped S v rate a s z i j univ,clipped_meas ..,
    clipped_local S v rate a s z i j univ,
    fun X hx => clipped_value hx (hc X hx) hv hr hs hb a z i j,?_⟩
  intro F hF hinc t
  rw [measure_exhaust hf hg,ENNReal.iSup_mul]
  refine iSup_le fun n => (boxed hc hclock hr hs hb v a z i j hF hinc t n).trans ?_
  apply measure_mono
  exact fun X h => ⟨lt_clipped_mono (subset_univ _) h.1,h.2⟩

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Addition
