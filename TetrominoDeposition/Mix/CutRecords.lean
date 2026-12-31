/-
Le Chen. Proof of D9 of plan (c), for L:mix-cut-radii: the bounds of L:mix-shell for a pair of
fields that is not a sample. L:mix-shell holds at almost every sample of the clocks. The
refilled field of a radius takes its clocks from two samples, and its failure set need not be
measurable. So L:mix-shell is used on the space of regular clocks, and its conclusion is read
at every measurable pair of fields with the law of two independent ones. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.RadiiTarget
public import TetrominoDeposition.Mix.Shell.Readers

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Cell (RecordZ AxisZ Copies Bits stored readCounts readBits storeField fieldOf)
open Graphical (Counts)
open Shells.Variables (Band side sampled span radius)
open Shell (ClockSpace Full Plenty onClocks toClock lift_clocks full_read)

universe v

section Comap

variable {A B A' B' : Type*} [mA : MeasurableSpace A] [mB : MeasurableSpace B]
  [mA' : MeasurableSpace A'] [mB' : MeasurableSpace B']

/-- Two laws on a space whose events are read by r agree if their images under r agree. -/
lemma ext_read {r : A → B} (hr : mA = mB.comap r) {μ ν : Measure A} (h : μ.map r = ν.map r) :
    μ = ν := by
  have mr : Measurable r := by rw [hr]; exact comap_measurable r
  refine Measure.ext fun s hs => ?_
  obtain ⟨t,ht,rfl⟩ : MeasurableSet[mB.comap r] s := hr ▸ hs
  rw [← Measure.map_apply mr ht,h,Measure.map_apply mr ht]

lemma read_prod {r : A → B} {r' : A' → B'} (hr : mA = mB.comap r) (hr' : mA' = mB'.comap r') :
    (inferInstance : MeasurableSpace (A × A')) =
      (inferInstance : MeasurableSpace (B × B')).comap (Prod.map r r') := by
  change mA.comap Prod.fst ⊔ mA'.comap Prod.snd =
    (mB.comap Prod.fst ⊔ mB'.comap Prod.snd).comap (Prod.map r r')
  rw [MeasurableSpace.comap_sup,MeasurableSpace.comap_comp,MeasurableSpace.comap_comp,hr,hr',
    MeasurableSpace.comap_comp,MeasurableSpace.comap_comp]
  rfl

end Comap

/-- The clocks behind a point of the clock space. -/
def clockOf (c : ClockSpace.{v}) : Counts × Bits := c.down.1

lemma clockOf_read : (inferInstance : MeasurableSpace ClockSpace.{v}) =
    (inferInstance : MeasurableSpace (Counts × Bits)).comap clockOf := by
  refine le_antisymm (fun s hs => ?_) (Measurable.comap_le
    (measurable_subtypeVal.comp measurable_down))
  obtain ⟨t,ht,e⟩ := measurable_up hs
  refine ⟨t,ht,?_⟩
  ext c
  exact Set.ext_iff.1 e c.down

/-- The clocks shown by a record. -/
def readClocks (x : RecordZ) : Counts × Bits := (readCounts x,readBits x)

lemma readClocks_meas : Measurable readClocks := Cell.readCounts_meas.prodMk Cell.readBits_meas

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

lemma onClocks_law : (onClocks X).law.map clockOf =
    (X.law.map (stored X.N X.B)).map readClocks := by
  have mr : Measurable (clockOf.{v}) := measurable_subtypeVal.comp measurable_down
  change (X.law.map (toClock X)).map clockOf = _
  rw [Measure.map_map mr (Shell.toClock_meas X),
    Measure.map_map readClocks_meas (Cell.stored_meas X.clocks)]
  refine Measure.map_congr ?_
  filter_upwards [Shell.toClock_eq X,Shell.clocks_plenty X] with ω h h'
  change (toClock X ω).down.1 = (readCounts (storeField (fieldOf (X.N ω) (X.B ω))),
    readBits (storeField (fieldOf (X.N ω) (X.B ω))))
  rw [h,Cell.readCounts_store h'.1,Cell.readBits_eq h'.1 h'.2]

lemma onClocks_stored : (onClocks X).law.map (stored (onClocks X).N (onClocks X).B) =
    X.law.map (stored X.N X.B) := by
  change (X.law.map (toClock X)).map _ = _
  rw [Measure.map_map (Cell.stored_meas (onClocks X).clocks) (Shell.toClock_meas X)]
  refine Measure.map_congr ?_
  filter_upwards [Shell.toClock_eq X] with ω h
  change storeField (fieldOf (toClock X ω).down.1.1 (toClock X ω).down.1.2) = _
  rw [h]
  rfl

lemma onClocks_copies : copiesLaw (onClocks X) = copiesLaw X := by
  unfold copiesLaw
  rw [onClocks_stored]

/-- Four maps at once. -/
def four {A B : Type*} (f : A → B) : (A × A) × (A × A) → (B × B) × (B × B) :=
  Prod.map (Prod.map f f) (Prod.map f f)

/-- **From samples to records, for two fields.** What holds at almost every sample of the clock
space holds at the clocks of almost every pair of fields with the law of two independent ones. -/
theorem ae_copies {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : Ω → Copies} (hg : MeasurePreserving g μ (copiesLaw X))
    (hf : ∀ᵐ ω ∂μ, ∀ i b, Full (side b (side i (g ω))))
    {p : (ClockSpace.{v} × ClockSpace.{v}) × (ClockSpace.{v} × ClockSpace.{v}) → Prop}
    (hp : ∀ᵐ w ∂((onClocks X).law.prod (onClocks X).law).prod
      ((onClocks X).law.prod (onClocks X).law), p w) :
    ∀ᵐ ω ∂μ, ∃ w, p w ∧ sampled (stored (onClocks X).N (onClocks X).B) w = g ω := by
  have mr : Measurable (clockOf.{v}) := measurable_subtypeVal.comp measurable_down
  have mb := readClocks_meas
  have := Cell.stored_prob X.clocks
  have hm (i b : Bool) : Measurable fun ω => side b (side i (g ω)) :=
    (Shells.Variables.side_meas b).comp ((Shells.Variables.side_meas i).comp hg.measurable)
  have hl (i b : Bool) := lift_clocks.{v} (mb.comp (hm i b))
    (hf.mono fun ω h => (full_read (h i b)).1)
  choose f mf ef using hl
  let G : Ω → (ClockSpace.{v} × ClockSpace.{v}) × (ClockSpace.{v} × ClockSpace.{v}) :=
    fun ω => ((f true true ω,f true false ω),(f false true ω,f false false ω))
  have mG : Measurable G :=
    ((mf _ _).prodMk (mf _ _)).prodMk ((mf _ _).prodMk (mf _ _))
  have hall : ∀ᵐ ω ∂μ, ∀ i b, clockOf (f i b ω) = readClocks (side b (side i (g ω))) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun b => ef i b
  have m2 : Measurable (Prod.map (clockOf.{v}) (clockOf.{v})) := mr.prodMap mr
  have n2 : Measurable (Prod.map readClocks readClocks) := mb.prodMap mb
  have e : μ.map G = ((onClocks X).law.prod (onClocks X).law).prod
      ((onClocks X).law.prod (onClocks X).law) := by
    refine ext_read (read_prod (read_prod clockOf_read clockOf_read)
      (read_prod clockOf_read clockOf_read)) ?_
    have i1 : IsProbabilityMeasure ((onClocks X).law.map clockOf) :=
      (Measure.isProbabilityMeasure_map_iff mr.aemeasurable).mpr inferInstance
    rw [Measure.map_map (m2.prodMap m2) mG,← Measure.map_prod_map _ _ m2 m2,
      ← Measure.map_prod_map _ _ mr mr,onClocks_law]
    have i2 : IsProbabilityMeasure ((X.law.map (stored X.N X.B)).map readClocks) :=
      (Measure.isProbabilityMeasure_map_iff mb.aemeasurable).mpr inferInstance
    rw [Measure.map_prod_map _ _ mb mb,Measure.map_prod_map _ _ n2 n2]
    change _ = (copiesLaw X).map _
    rw [← hg.map_eq,Measure.map_map (n2.prodMap n2) hg.measurable]
    refine Measure.map_congr ?_
    filter_upwards [hall] with ω h
    exact Prod.ext (Prod.ext (h true true) (h true false)) (Prod.ext (h false true) (h false false))
  have hq := ae_of_ae_map mG.aemeasurable (e.symm ▸ hp)
  filter_upwards [hq,hall,hf] with ω h1 h2 h3
  refine ⟨G ω,h1,?_⟩
  have key (i b : Bool) : stored (onClocks X).N (onClocks X).B (f i b ω) =
      side b (side i (g ω)) := by
    change storeField (fieldOf (clockOf (f i b ω)).1 (clockOf (f i b ω)).2) = _
    rw [h2]
    exact (full_read (h3 i b)).2.symm
  exact Prod.ext (Prod.ext (key true true) (key true false))
    (Prod.ext (key false true) (key false false))

/-! ### One diagram and its version on the clock space -/

lemma onClocks_scale {t₀ : ℝ} {A : ℝ → ℝ} (h : ScaleFrom X t₀ A) :
    ScaleFrom (onClocks X) t₀ A := by
  intro s hs
  have := h s hs
  unfold IsScale at this ⊢
  rwa [Shell.onClocks_speed]

lemma onClocks_supports {qs lam : ℝ} (h : Supports X qs lam) : Supports (onClocks X) qs lam := by
  unfold Supports at h ⊢
  rwa [Shell.onClocks_speed]

lemma onClocks_shape (lam h x : ℝ) : costShape (onClocks X) lam h x = costShape X lam h x := by
  unfold costShape
  rw [Shell.onClocks_speed]

lemma onClocks_cost (p : Shells.History) : historyCost (onClocks X) p = historyCost X p := by
  unfold historyCost pathCost
  rw [Shell.onClocks_speed]
  rfl

lemma onClocks_bound {A : ℝ → ℝ} {t₀ qs lam ε C G u : ℝ} {k : ℕ} {I : Band} {Y : AxisZ}
    (h : ShellBound (onClocks X) A t₀ qs lam ε C G k I u Y) :
    ShellBound X A t₀ qs lam ε C G k I u Y := by
  obtain ⟨h1,h2,h3⟩ := h
  simp only [onClocks_shape,onClocks_cost] at h1 h2 h3
  exact ⟨h1,h2,h3⟩

/-- The shell variables of the clock space serve X as well. -/
lemma onClocks_readers {A : ℝ → ℝ} {t₀ D F : ℝ} {U : Band → ℕ → RecordZ × RecordZ → ℝ}
    (h : ShellReaders (onClocks X) A t₀ D F U) : ShellReaders X A t₀ D F U := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := h
  rw [onClocks_copies] at h6
  simp only [onClocks_copies] at h7
  exact ⟨h1,h2,h3,h4,h5,h6,h7⟩

variable {X} in
/-- A larger budget keeps the bounds of a shell. -/
lemma ShellBound.mono {A : ℝ → ℝ} {t₀ qs lam ε C G u u' : ℝ} {k : ℕ} {I : Band} {Y : AxisZ}
    (hu : 0 ≤ u) (huu : u ≤ u') (hC : 0 ≤ C) (hG : 0 ≤ G) (hA : ∀ s, t₀ ≤ s → 0 ≤ A s)
    (h : ShellBound X A t₀ qs lam ε C G k I u Y) :
    ShellBound X A t₀ qs lam ε C G k I u' Y := by
  have hV (h' : ℝ) (x y : ℤ) : 0 ≤ costBudget A t₀ (span I) u 0 h' x y ∧
      costBudget A t₀ (span I) u 0 h' x y ≤ costBudget A t₀ (span I) u' 0 h' x y := by
    unfold costBudget
    have hs := Shell.span_pos I
    have a1 : 0 ≤ Real.log (2 + span I / max 1 h') := Real.log_nonneg (by
      have : 0 ≤ span I / max 1 h' := by positivity
      linarith)
    have a2 : 0 ≤ Real.log (2 + min |(x:ℝ) - 0| |(y:ℝ) - 0| / A (max (span I) t₀) ^ 2) :=
      Real.log_nonneg (by
        have : 0 ≤ min |(x:ℝ) - 0| |(y:ℝ) - 0| / A (max (span I) t₀) ^ 2 := by positivity
        linarith)
    exact ⟨by positivity,by linarith⟩
  have hP (h' : ℝ) (x y : ℤ) : C * costBudget A t₀ (span I) u 0 h' x y ^ k ≤
      C * costBudget A t₀ (span I) u' 0 h' x y ^ k :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hV h' x y).1 (hV h' x y).2 k) hC
  have hQ (h' : ℝ) (x y : ℤ) : C * A (max h' t₀) * costBudget A t₀ (span I) u 0 h' x y ^ k ≤
      C * A (max h' t₀) * costBudget A t₀ (span I) u' 0 h' x y ^ k := by
    have := mul_le_mul_of_nonneg_left (hP h' x y) (hA (max h' t₀) (le_max_right _ _))
    linarith
  refine ⟨fun p hp hI => ?_,fun a b ha hb hI x y hq hc => ?_,fun a b ha hb hI x => ?_⟩
  · have := h.lower p hp hI
    dsimp only at this ⊢
    linarith [hQ (ageBetween X p.first p.last) p.start p.finish]
  · obtain ⟨p,hp,hle⟩ := h.upper a b ha hb hI x y hq ((hP _ x y).trans hc)
    exact ⟨p,hp,hle.trans (by linarith [hQ (ageBetween X a b) x y])⟩
  · obtain ⟨p,hp,hs,hle⟩ := h.stay a b ha hb hI x
    exact ⟨p,hp,hs,hle.trans (mul_le_mul_of_nonneg_left (by linarith) hG)⟩

/-- **The good field of a pair.** The variables U come from the clock space, and g is any measurable
pair of fields with the right law. Where U passes at the radius r in every shell, the first field of
the pair is good at r. -/
theorem good_of_reads {A : ℝ → ℝ} {t₀ qs lam ε C G D F : ℝ} {k : ℕ}
    {U : Band → ℕ → RecordZ × RecordZ → ℝ} (hA : ∀ s, t₀ ≤ s → 0 ≤ A s) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hU : ShellReaders (onClocks X) A t₀ D F U)
    (hs : ∀ᵐ w ∂((onClocks X).law.prod (onClocks X).law).prod
      ((onClocks X).law.prod (onClocks X).law), ShellsHold (onClocks X) A t₀ qs lam ε C G D k U
        (sampled (stored (onClocks X).N (onClocks X).B) w))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → Copies}
    (hg : MeasurePreserving g μ (copiesLaw X))
    (hf : ∀ᵐ ω ∂μ, ∀ i b, Full (side b (side i (g ω)))) :
    ∀ᵐ ω ∂μ, ∀ κ Z r, (∀ I, U I 0 (ageRead X I (g ω)) ≤ shellAllowance κ Z r (span I)) →
      GoodField X A t₀ qs lam ε C G k κ Z r (g ω).1 := by
  filter_upwards [ae_copies X hg hf hs] with ω hω κ Z r hr
  obtain ⟨w,hw,e⟩ := hω
  rw [e] at hw
  obtain ⟨h1,h2⟩ := hw [] true
  refine ⟨h1,fun I => (h2 I).1,fun I => ?_⟩
  exact (onClocks_bound X ((h2 I).2 0 (by simp))).mono (zero_le_one.trans (hU.one_le I 0 _))
    (hr I) hC hG hA

end TetrominoDeposition.Mix
