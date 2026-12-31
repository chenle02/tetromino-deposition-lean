/-
Le Chen. Towards the second test of L:mix-n-f08: the redrawn field as a
diagram when the second factor carries only what the box shows. The failures of the exclusions
are not known to be measurable; on this space a section of a measurable hull is an event of
the box. Here "almost every" is replaced by one measurable null set of clock fields, so
nothing is lost on the smaller sigma-algebra. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.GoodChangeGiven
public import TetrominoDeposition.Mix.CutSwapLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter TopologicalSpace

namespace TetrominoDeposition.Mix

open Graphical (Counts Time good regular)
open Ages (Diagram)
open Cell (Bits ClockField clocksOf clocks_meas fieldOf markOf markOf_meas SitePaths field_sites
  region region_meas counts_mono field_hull)
open Cell.Competition (countsOf countsOf_meas countsOf_field)
open Cell.BoxRedraw (redraw redraw_meas redraw_law redraw_on redraw_off strip outside join
  join_meas)
open Cell.Slab (reread reread_meas reread_field cadlag_ext redraw_sites)

universe v

/-! ### One measurable null set of fields -/

/-- Off one measurable null set of clock fields, a field with paths is that of good counts. -/
lemma real_fields {S : Type v} [MeasurableSpace S] (X : Diagram S) : ∃ E : Set ClockField,
    MeasurableSet E ∧ X.law (clocksOf X.N X.B ⁻¹' E) = 0 ∧
      ∀ x, SitePaths x → x ∉ E → good (countsOf x) ∧ fieldOf (countsOf x) (markOf x) = x := by
  obtain ⟨T,hT,hT0,hc⟩ := field_hull.{v} X.clocks (Bad := fun n _ => ¬ good n) (e := 0) (by
    intro Ω' _ P' _ N' B' h'
    exact le_of_eq (ae_iff.1 (Graphical.depth_and_good h'.1).2))
  let D : Set ClockField := ⋂ p : Cell.Tag, ⋂ r : ℕ,
    {x | reread x p (denseSeq Time r) = x p (denseSeq Time r)}
  have hD : MeasurableSet D := by
    refine MeasurableSet.iInter fun p => MeasurableSet.iInter fun r => measurableSet_eq_fun ?_ ?_
    · exact (show Measurable fun y : ClockField => y p (denseSeq Time r) by fun_prop).comp
        reread_meas
    · fun_prop
  refine ⟨T ∪ Dᶜ,hT.union hD.compl,?_,fun x hx hE => ?_⟩
  · rw [preimage_union]
    refine measure_union_null (le_antisymm hT0 zero_le) ?_
    change X.law {ω | ¬ clocksOf X.N X.B ω ∈ D} = 0
    rw [← ae_iff]
    filter_upwards [Graphical.regular_ae X.clocks.1] with ω hn
    refine mem_iInter.2 fun p => mem_iInter.2 fun r => ?_
    change reread (fieldOf (X.N ω) (X.B ω)) p _ = fieldOf (X.N ω) (X.B ω) p _
    rw [reread_field hn]
  · rw [mem_union, not_or, notMem_compl_iff] at hE
    have k := not_not.1 (mt (hc x hx) hE.1)
    refine ⟨k,funext fun q => cadlag_ext (field_sites k.1 _ q).2.2 (hx q).2.2 fun r => ?_⟩
    exact mem_iInter.1 (mem_iInter.1 hE.2 q) r

/-! ### Reading a redrawn field, at every point -/

section Read

variable {S : Type v} [MeasurableSpace S] (X : Diagram S) {Z : Set ℤ} {A B : Time}

/-- On the sticky clock a redrawn field reads as the replaced clocks and noise. -/
lemma read_redraw (h : A ≤ B) {x y : ClockField} (hx : SitePaths x) (hy : SitePaths y) :
    readField X (redraw Z (X.physical A) (X.physical B) x y) =
      (swapCounts Z A B (readField X x).1 (readField X y).1,
        swapNoise Z A B (readField X x).2 (readField X y).2) := by
  have hφ : Monotone fun t : Time => X.physical t := fun _ _ k => physical_mono X k
  refine Prod.ext ?_ ?_
  · funext z t
    change redraw Z (X.physical A) (X.physical B) x y (z,true) (X.physical t) = _
    by_cases hz : z ∈ Z
    · have k := redraw_clamp hφ h hx hy (p := (z,true)) hz t
      have hc : A ≤ clampTime A B t := le_min (le_max_left _ _) h
      have k₁ := (hy (z,true)).2.1 (hφ hc)
      have k₂ := (hx (z,true)).2.1 (hφ hc)
      simp only [swapCounts, hz, ite_true]
      change redraw Z (X.physical A) (X.physical B) x y (z,true) (X.physical t) =
        x (z,true) (X.physical t) + (y (z,true) (X.physical (clampTime A B t)) -
            y (z,true) (X.physical A)) -
          (x (z,true) (X.physical (clampTime A B t)) - x (z,true) (X.physical A))
      dsimp only at k k₁ k₂
      omega
    · simp only [swapCounts, hz, ite_false]
      exact redraw_off (hx (z,true)).1 hz _ _
  · funext z t
    change X.d * (redraw Z (X.physical A) (X.physical B) x y (z,false) (X.physical t) : ℝ) -
      X.drift * t = _
    by_cases hz : z ∈ Z
    · have k := congrArg (Nat.cast (R := ℝ)) (redraw_clamp hφ h hx hy (p := (z,false)) hz t)
      push_cast at k
      simp only [swapNoise, hz, ite_true]
      change X.d * (redraw Z (X.physical A) (X.physical B) x y (z,false) (X.physical t) : ℝ) -
          X.drift * t =
        (X.d * (x (z,false) (X.physical t) : ℝ) - X.drift * t) +
          ((X.d * (y (z,false) (X.physical (clampTime A B t)) : ℝ) -
              X.drift * clampTime A B t) -
            (X.d * (y (z,false) (X.physical A) : ℝ) - X.drift * A)) -
          ((X.d * (x (z,false) (X.physical (clampTime A B t)) : ℝ) -
              X.drift * clampTime A B t) -
            (X.d * (x (z,false) (X.physical A) : ℝ) - X.drift * A))
      linear_combination X.d * k
    · simp only [swapNoise, hz, ite_false]
      rw [redraw_off (hx (z,false)).1 hz]
      rfl

lemma physical_scaled (t : Time) : X.physical ((X.α : ℝ).toNNReal * t : Time) = t := by
  apply NNReal.eq
  have h := X.pos
  unfold Diagram.physical
  rw [NNReal.coe_mul, Real.coe_toNNReal _ h.le, mul_div_cancel_left₀ _ h.ne']
  exact Real.coe_toNNReal _ t.2

/-- The counts of the strip are read from the box, on fields with paths. -/
lemma strip_box (Z : Set ℤ) (h : A ≤ B) : ∃ R : (Z → Time → ℕ × ℝ) → Cell.Observation → ℕ,
    Measurable R ∧ ∀ x : ClockField, SitePaths x →
      region (strip Z (X.physical A) (X.physical B)) x = R (boxInput Prod.fst Prod.snd Z A B
        (readField X x)) := by
  classical
  let back : Time → Time := fun t => (X.α : ℝ).toNNReal * t
  -- the rings of a site from A to a physical time
  let C : Bool → Z → Time → (Z → Time → ℕ × ℝ) → ℕ := fun e z t f =>
    if e then (f z (back t)).1 else
      ⌊((f z (back t)).2 + X.drift * ((clampTime A B (back t) : ℝ) - A)) / X.d⌋₊
  have mC (e : Bool) (z : Z) (t : Time) : Measurable (C e z t) := by
    have v : Measurable fun f : Z → Time → ℕ × ℝ => f z (back t) :=
      (measurable_pi_apply _).comp (measurable_pi_apply z)
    cases e
    · simp only [C, Bool.false_eq_true, ite_false]
      exact Nat.measurable_floor.comp ((v.snd.add_const _).div_const _)
    · simp only [C, ite_true]
      exact v.fst
  have hC (e : Bool) (z : Z) (t : Time) (h1 : X.physical A ≤ t) (h2 : t ≤ X.physical B)
      (x : ClockField) (hx : SitePaths x) :
      C e z t (boxInput Prod.fst Prod.snd Z A B (readField X x)) =
        x (z,e) t - x (z,e) (X.physical A) := by
    have pc : X.physical (clampTime A B (back t)) = t := by
      have hp : X.physical (back t) = t := physical_scaled X t
      rcases le_total (back t) A with c | c
      · have := physical_mono X c
        rw [hp] at this
        rw [clamp_below h c]
        exact le_antisymm h1 this
      rcases le_total (back t) B with c' | c'
      · rw [clamp_mid c c', hp]
      · have := physical_mono X c'
        rw [hp] at this
        rw [clamp_above c']
        exact le_antisymm this h2
    cases e
    · simp only [C, Bool.false_eq_true, ite_false]
      change ⌊((X.d * (x (z,false) (X.physical (clampTime A B (back t))) : ℝ) -
          X.drift * clampTime A B (back t) - (X.d * (x (z,false) (X.physical A) : ℝ) -
            X.drift * A)) + X.drift * ((clampTime A B (back t) : ℝ) - A)) / X.d⌋₊ = _
      rw [pc]
      have k := (hx (z,false)).2.1 h1
      rw [show ((X.d * (x (z,false) t : ℝ) - X.drift * clampTime A B (back t) -
          (X.d * (x (z,false) (X.physical A) : ℝ) - X.drift * A)) +
            X.drift * ((clampTime A B (back t) : ℝ) - A)) / X.d =
          ((x (z,false) t - x (z,false) (X.physical A) : ℕ) : ℝ) by
        rw [Nat.cast_sub k, div_eq_iff X.d_pos.ne']; ring]
      exact Nat.floor_natCast _
    · simp only [C, ite_true]
      change x (z,true) (X.physical (clampTime A B (back t))) - x (z,true) (X.physical A) = _
      rw [pc]
  let R : (Z → Time → ℕ × ℝ) → Cell.Observation → ℕ := fun f o =>
    if hz : o.1.1 ∈ Z then
      if o.2.1 < o.2.2 ∧ X.physical A ≤ o.2.1 ∧ o.2.2 ≤ X.physical B then
        C o.1.2 ⟨o.1.1,hz⟩ o.2.2 f - C o.1.2 ⟨o.1.1,hz⟩ o.2.1 f else 0
    else 0
  refine ⟨R,Measurable.of_eval fun o => ?_,fun x hx => ?_⟩
  · simp only [R]
    split_ifs
    · exact (mC _ _ _).sub (mC _ _ _)
    · exact measurable_const
    · exact measurable_const
  funext ⟨⟨z,e⟩,s,t⟩
  simp only [R, region]
  by_cases hst : s < t
  · have key : (s ≤ t ∧ Ioc s t ⊆ strip Z (X.physical A) (X.physical B) (z,e)) ↔
        z ∈ Z ∧ X.physical A ≤ s ∧ t ≤ X.physical B := by
      constructor
      · rintro ⟨-,k⟩
        have k1 := k ⟨hst,le_rfl⟩
        refine ⟨k1.1,le_of_not_gt fun c => ?_,k1.2.2⟩
        obtain ⟨u,u1,u2⟩ := exists_between (lt_min c hst)
        exact absurd (k ⟨u1,(u2.trans_le (min_le_right _ _)).le⟩).2.1
          (u2.trans_le (min_le_left _ _)).le.not_gt
      · rintro ⟨hz,k1,k2⟩
        exact ⟨hst.le,fun u hu => ⟨hz,k1.trans_lt hu.1,hu.2.trans k2⟩⟩
    by_cases hz : z ∈ Z
    · by_cases hk : X.physical A ≤ s ∧ t ≤ X.physical B
      · rw [ite_eq_left (key.mpr ⟨hz,hk⟩), dite_eq_left hz, ite_eq_left ⟨hst,hk⟩,
          hC e ⟨z,hz⟩ t (hk.1.trans hst.le) hk.2 x hx,
          hC e ⟨z,hz⟩ s hk.1 (hst.le.trans hk.2) x hx]
        have := (hx (z,e)).2.1 hk.1
        have := (hx (z,e)).2.1 hst.le
        dsimp only
        omega
      · rw [ite_eq_right fun c => hk (key.mp c).2, dite_eq_left hz,
          ite_eq_right fun c => hk c.2]
    · rw [ite_eq_right fun c => hz (key.mp c).1, dite_eq_right hz]
  · have l : (if s ≤ t ∧ Ioc s t ⊆ strip Z (X.physical A) (X.physical B) (z,e) then
        x (z,e) t - x (z,e) s else 0) = 0 := by
      split_ifs with c
      · rw [le_antisymm c.1 (not_lt.mp hst), Nat.sub_self]
      · rfl
    rw [l]
    split_ifs with c c'
    · exact absurd c'.1 hst
    · rfl
    · rfl

end Read

/-! ### Restriction to the points with a property -/

/-- A diagram restricted to a measurable set of full measure on which P holds everywhere. -/
lemma nice_part {S : Type v} [MeasurableSpace S] (X : Diagram S) {P : S → Prop}
    (hP : ∀ᵐ ω ∂X.law, P ω) : ∃ T : Set S, (∀ᵐ ω ∂X.law, ω ∈ T) ∧ (∀ ω ∈ T, P ω) ∧
      ∃ X' : Diagram T, X'.α = X.α ∧ (∀ ω, X'.N ω = X.N ω) ∧ (∀ ω, X'.B ω = X.B ω) ∧
        MeasurePreserving (Subtype.val : T → S) X'.law X.law := by
  obtain ⟨C,hC,mC,zC⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  have aT : ∀ᵐ ω ∂X.law, ω ∈ Cᶜ := by
    rw [ae_iff]
    simpa using zC
  let μ : Measure (Cᶜ : Set S) := X.law.comap Subtype.val
  have hv : MeasurePreserving (Subtype.val : (Cᶜ : Set S) → S) μ X.law :=
    ⟨measurable_subtypeVal,(map_comap_subtypeVal mC.compl X.law).trans
      (Measure.restrict_eq_self_of_ae_mem aT)⟩
  have hμ : IsProbabilityMeasure μ := ⟨by
    rw [← preimage_univ (f := (Subtype.val : (Cᶜ : Set S) → S)),
      hv.measure_preimage MeasurableSet.univ.nullMeasurableSet,measure_univ]⟩
  exact ⟨Cᶜ,aT,fun ω hω => by_contra fun hn => hω (hC hn),
    { α := X.α, pos := X.pos, law := μ, prob := hμ, N := fun ω => X.N ω, B := fun ω => X.B ω,
      clocks := Cell.pull_marked X.clocks hv },rfl,fun _ => rfl,fun _ => rfl,hv⟩

/-! ### The diagram Q -/

section Coarse

variable {S S' : Type v} [MeasurableSpace S] [MeasurableSpace S'] (X : Diagram S) {κ : S → S'}
  {N' : S' → Counts} {B' : S' → Bits} {Z : Set ℤ} {A B : Time}

/-- **The redrawn field on a coarse second factor.** Every point of both factors is good, and the
second factor need only make the box measurable. Then the redrawn field is a diagram with the same
fraction. Off a null set it reads as the replaced clocks and noise. -/
theorem coarse_diagram (hκ : Measurable κ) (hN : ∀ s, good (X.N s)) (hN' : ∀ s, good (N' s))
    (eN : ∀ s, N' (κ s) = X.N s) (eB : ∀ s, B' (κ s) = X.B s) (h : A ≤ B)
    (hbox : Measurable fun s' => boxInput Prod.fst Prod.snd Z A B
      (readField X (fieldOf (N' s') (B' s')))) :
    ∃ Q : Diagram (S × S'), Q.α = X.α ∧ Q.law = X.law.prod (X.law.map κ) ∧
      ∀ᵐ p ∂Q.law, good (Q.N p) ∧
        eClocks Q p = swapCounts Z A B (eClocks X p.1) (readField X (fieldOf (N' p.2) (B' p.2))).1 ∧
        sNoise Q p = swapNoise Z A B (sNoise X p.1)
          (readField X (fieldOf (N' p.2) (B' p.2))).2 := by
  let ν := X.law.map κ
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hκ.aemeasurable).mpr inferInstance
  have hg : MeasurePreserving (Prod.map id κ) (X.law.prod X.law) (X.law.prod ν) :=
    (MeasurePreserving.id X.law).prod ⟨hκ,rfl⟩
  let x : S → ClockField := clocksOf X.N X.B
  let y : S' → ClockField := fun s' => fieldOf (N' s') (B' s')
  have hx (s : S) : SitePaths (x s) := field_sites (hN s).1 _
  have hy (s : S') : SitePaths (y s) := field_sites (hN' s).1 _
  let G : S × S' → ClockField := fun p =>
    redraw Z (X.physical A) (X.physical B) (x p.1) (y p.2)
  have hAB := physical_mono X h
  obtain ⟨R,mR,hR⟩ := strip_box X Z h
  have mG : Measurable G := by
    have m1 : Measurable fun s => region (outside Z (X.physical A) (X.physical B)) (x s) :=
      (region_meas _).comp (clocks_meas X.clocks)
    have m2 : Measurable fun s => region (strip Z (X.physical A) (X.physical B)) (y s) := by
      have e : (fun s => region (strip Z (X.physical A) (X.physical B)) (y s)) =
          fun s => R (boxInput Prod.fst Prod.snd Z A B (readField X (y s))) :=
        funext fun s => hR _ (hy s)
      rw [e]
      exact mR.comp hbox
    exact (join_meas Z _ _).comp ((m1.comp measurable_fst).prodMk (m2.comp measurable_snd))
  have eG : G ∘ Prod.map id κ = swapField X Z A B := by
    funext p
    change redraw Z _ _ (x p.1) (fieldOf (N' (κ p.2)) (B' (κ p.2))) = _
    rw [eN, eB]
    rfl
  have law : (X.law.prod ν).map G = X.law.map x := by
    rw [← hg.map_eq, Measure.map_map mG hg.measurable, eG]
    exact swapField_law X Z h
  have paths (p : S × S') : SitePaths (G p) := redraw_sites hAB (hx _) (hy _)
  have mg : Measurable fun f : ClockField => (countsOf f,markOf f) :=
    countsOf_meas.prodMk markOf_meas
  obtain ⟨E,mE,hE,real⟩ := real_fields X
  have aE : ∀ᵐ p ∂(X.law.prod ν), G p ∉ E := by
    refine (measure_eq_zero_iff_ae_notMem (μ := X.law.prod ν) (s := G ⁻¹' E)).1 ?_
    rw [← Measure.map_apply mG mE, law, Measure.map_apply (clocks_meas X.clocks) mE]
    exact hE
  have ident : IdentDistrib (fun ω => (X.N ω,X.B ω))
      (fun p => (countsOf (G p),markOf (G p))) X.law (X.law.prod ν) := by
    refine ⟨(X.clocks.1.1.prodMk X.clocks.2.1).aemeasurable,(mg.comp mG).aemeasurable,?_⟩
    change _ = (X.law.prod ν).map ((fun f : ClockField => (countsOf f,markOf f)) ∘ G)
    rw [← Measure.map_map mg mG, law, Measure.map_map mg (clocks_meas X.clocks)]
    refine Measure.map_congr ?_
    filter_upwards [field_back X] with ω hω
    exact (Prod.ext hω.1 hω.2).symm
  let Q : Diagram (S × S') :=
    { α := X.α
      pos := X.pos
      law := X.law.prod ν
      prob := inferInstance
      N := fun p => countsOf (G p)
      B := fun p => markOf (G p)
      clocks := by
        refine marked_same X.clocks (countsOf_meas.comp mG) (markOf_meas.comp mG) ?_ ident
        filter_upwards [aE] with p hp i
        have k := (real _ (paths p) hp).1.1 i
        exact ⟨k.1,k.2.1,k.2.2.1⟩ }
  refine ⟨Q,rfl,rfl,?_⟩
  filter_upwards [show ∀ᵐ p ∂Q.law, G p ∉ E from aE] with p hp
  obtain ⟨g,e⟩ := real _ (paths p) hp
  have k : (eClocks Q p,sNoise Q p) = readField X (G p) := by
    change readField X (fieldOf (countsOf (G p)) (markOf (G p))) = _
    rw [e]
  rw [read_redraw X h (hx p.1) (hy p.2)] at k
  exact ⟨g,congrArg Prod.fst k,congrArg Prod.snd k⟩

end Coarse

end TetrominoDeposition.Mix
