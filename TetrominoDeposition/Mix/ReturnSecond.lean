/-
Le Chen. The second test of L:mix-n-f08 on the repaired statement. A
failure that moves between fields with the same box, with one bound for all diagrams of the
fraction, lies in an event of the box with that bound (`box_event`). One test serves every
diagram, because each maps onto the canonical space. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ReturnRedraw
public import TetrominoDeposition.Mix.ReturnLocal
public import TetrominoDeposition.Mix.ReturnEveryTarget
public import TetrominoDeposition.Mix.LocalClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time good regular)
open Ages (Diagram)
open Cell (Bits marks fieldOf pull_marked)
open Cell.Chord (Film frames flags tape build_model onto_model)
open Bridge (stickyBridge)

universe v

/-! ### Fields of diagrams with the same fraction -/

lemma field_eq {S T : Type*} [MeasurableSpace S] [MeasurableSpace T] {X : Diagram S}
    {Y : Diagram T} (e : X.α = Y.α) {a : S} {b : T} (hN : X.N a = Y.N b) (hB : X.B a = Y.B b) :
    field X a = field Y b := by
  unfold field eClocks sNoise Diagram.drift Diagram.d Diagram.physical
  rw [e, hN, hB]

/-- One diagram onto which every diagram with the fraction of X maps. -/
lemma canonical {S : Type v} [MeasurableSpace S] (X : Diagram S) :
    ∃ (S₀ : Type v) (_ : MeasurableSpace S₀) (X₀ : Diagram S₀), X₀.α = X.α ∧
      ∀ (T : Type v) [MeasurableSpace T] (Y : Diagram T), Y.α = X.α →
        ∃ f : T → S₀, MeasurePreserving f Y.law X₀.law ∧
          ∀ᵐ ω ∂Y.law, field X₀ (f ω) = field Y ω := by
  obtain ⟨ρ,_,hρ,-,-,-⟩ := build_model X.clocks
  let q : ULift.{v} Film ≃ᵐ Film := MeasurableEquiv.ulift
  let P := ρ.map q.symm
  have hq : MeasurePreserving q P ρ := q.symm.measurePreserving_symm ρ
  have hP : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff q.symm.measurable.aemeasurable).2 inferInstance
  let X₀ : Diagram (ULift.{v} Film) :=
    { α := X.α, pos := X.pos, law := P, prob := hP, N := frames ∘ q, B := flags ∘ q,
      clocks := pull_marked hρ hq }
  refine ⟨_,_,X₀,rfl,fun T _ Y e => ?_⟩
  obtain ⟨f,hf,ht⟩ := onto_model (e ▸ Y.clocks) hρ
  refine ⟨q.symm ∘ f,(q.symm.measurable.measurePreserving ρ).comp hf,?_⟩
  filter_upwards [ht] with ω hω
  refine field_eq (X := X₀) e.symm ?_ ?_
  · exact congrArg Prod.fst hω
  · funext p
    exact congrArg (fun g => (g p).2) (congrArg Prod.snd hω)

/-- A diagram with the fraction of X has the same law of the field. -/
lemma law_same {S T : Type v} [MeasurableSpace S] [MeasurableSpace T] {X : Diagram S}
    {Y : Diagram T} (e : Y.α = X.α) : fieldLaw Y = fieldLaw X := by
  obtain ⟨S₀,_,X₀,-,h⟩ := canonical X
  have k {U : Type v} [MeasurableSpace U] (V : Diagram U) (hV : V.α = X.α) :
      fieldLaw V = fieldLaw X₀ := by
    obtain ⟨f,hf,he⟩ := h U V hV
    change V.law.map (field V) = X₀.law.map (field X₀)
    rw [← hf.map_eq, Measure.map_map (given_field_meas X₀) hf.measurable]
    exact Measure.map_congr (he.mono fun ω hω => hω.symm)
  rw [k Y e, k X rfl]

/-! ### An event of the box that contains the failures -/

section Event

variable {Z : Set ℤ} {A B : Time}

lemma field_box_meas {S : Type*} [MeasurableSpace S] (X : Diagram S) (Z : Set ℤ) (A B : Time) :
    Measurable fun ω => boxInput Prod.fst Prod.snd Z A B (field X ω) := by
  have := given_field_meas X
  refine Measurable.of_eval fun z => Measurable.of_eval fun t => ?_
  have v (t : Time) : Measurable fun ω => (field X ω).1 z t := by fun_prop
  have w (t : Time) : Measurable fun ω => (field X ω).2 z t := by fun_prop
  exact ((v _).sub (v _)).prodMk ((w _).sub (w _))

lemma field_nice {S : Type v} [MeasurableSpace S] (X : Diagram S) (A : Time) :
    ∀ᵐ ω ∂X.law, NicePath A (field X ω).1 (field X ω).2 := by
  have h := (stickyBridge S X).1.toStickyNoise
  filter_upwards [(Graphical.depth_and_good h.clocks).2,h.cadlag,
    ae_all_iff.mpr fun i => sticky_left h i A] with ω h1 h2 h3
  exact ⟨h1,h2,h3⟩

/-- The hull, when every point is good and the second space carries only the box. -/
lemma coarse_event {S S' : Type v} [MeasurableSpace S] [MeasurableSpace S'] (X : Diagram S)
    {κ : S → S'} (hκ : Measurable κ) {N' : S' → Counts} {B' : S' → Bits}
    (hN : ∀ s, good (X.N s)) (hN' : ∀ s, good (N' s))
    (eN : ∀ s, N' (κ s) = X.N s) (eB : ∀ s, B' (κ s) = X.B s) (hAB : A ≤ B)
    (hbox : Measurable fun s' => boxInput Prod.fst Prod.snd Z A B
      (readField X (fieldOf (N' s') (B' s'))))
    (nice : ∀ s, NicePath A (field X s).1 (field X s).2)
    (nice' : ∀ s', NicePath A (readField X (fieldOf (N' s') (B' s'))).1
      (readField X (fieldOf (N' s') (B' s'))).2)
    {Fail Bad : Counts → Noise → Prop} {ε : ℝ≥0∞}
    (bound : ∀ (T : Type v) [MeasurableSpace T] (Q : Diagram T), Q.α = X.α →
      Q.law {ω | Bad (eClocks Q ω) (sNoise Q ω)} ≤ ε)
    (move : ∀ (n m : Counts) (w u : Noise), good n → good m → (∀ i, IsCadlag (w i)) →
      (∀ i, IsCadlag (u i)) → SameInBox Z A B n m w u → Fail n w → Bad m u) :
    ∃ K : Set S', MeasurableSet K ∧
      (∀ s', Fail (readField X (fieldOf (N' s') (B' s'))).1
        (readField X (fieldOf (N' s') (B' s'))).2 → s' ∈ K) ∧
      X.law (κ ⁻¹' K) ≤ ε := by
  obtain ⟨Q,hα,hl,read⟩ := coarse_diagram X (Z := Z) hκ hN hN' eN eB hAB hbox
  have hκ' : MeasurePreserving κ X.law (X.law.map κ) := ⟨hκ,rfl⟩
  have : IsProbabilityMeasure (X.law.map κ) :=
    (Measure.isProbabilityMeasure_map_iff hκ.aemeasurable).mpr inferInstance
  let Off : S × S' → Prop := fun p =>
    NicePath A (eClocks Q p) (sNoise Q p) ∧
      eClocks Q p = swapCounts Z A B (eClocks X p.1) (readField X (fieldOf (N' p.2) (B' p.2))).1 ∧
      sNoise Q p = swapNoise Z A B (sNoise X p.1) (readField X (fieldOf (N' p.2) (B' p.2))).2
  have hO : Q.law {p | ¬ Off p} = 0 := by
    rw [← ae_iff]
    filter_upwards [read,field_nice Q A] with p h1 h2
    exact ⟨h2,h1.2⟩
  let D := {p | Bad (eClocks Q p) (sNoise Q p)} ∪ {p | ¬ Off p}
  let H := toMeasurable Q.law D
  have mH : MeasurableSet H := measurableSet_toMeasurable _ _
  have hH : Q.law H ≤ ε := by
    rw [measure_toMeasurable]
    refine (measure_union_le _ _).trans ?_
    rw [hO, add_zero]
    exact bound _ Q hα
  rw [hl, Measure.prod_apply mH] at hH
  obtain ⟨s,hs⟩ := exists_le_lintegral (μ := X.law)
    (measurable_measure_prodMk_left (ν := X.law.map κ) mH).aemeasurable
  refine ⟨Prod.mk s ⁻¹' H,measurable_prodMk_left mH,fun s' hs' => ?_,?_⟩
  · refine subset_toMeasurable _ _ ?_
    by_contra hD
    simp only [D, mem_union, mem_ofPred_eq, not_or, not_not] at hD
    obtain ⟨h1,h2,h3,h4⟩ := hD
    refine h1 (move _ _ _ _ (nice' s').1 h2.1 (nice' s').2.1 h2.2.1 ?_ hs')
    rw [h3, h4]
    exact (swap_same hAB (nice s) (nice' s')).symm
  · rw [← hκ'.measure_preimage (measurable_prodMk_left mH).nullMeasurableSet] at hs
    exact hs.trans hH

/-- **An event of the box contains the failures and has their bound.** A failure moves to every
field with the same box, or that field is bad; the bad fields have one bound for all diagrams with
the fraction. -/
theorem box_event {S : Type v} [MeasurableSpace S] (X : Diagram S) (Z : Set ℤ) (hAB : A ≤ B)
    {Fail Bad : Counts → Noise → Prop} {ε : ℝ≥0∞}
    (bound : ∀ (T : Type v) [MeasurableSpace T] (Q : Diagram T), Q.α = X.α →
      Q.law {ω | Bad (eClocks Q ω) (sNoise Q ω)} ≤ ε)
    (move : ∀ (n m : Counts) (w u : Noise), good n → good m → (∀ i, IsCadlag (w i)) →
      (∀ i, IsCadlag (u i)) → SameInBox Z A B n m w u → Fail n w → Bad m u) :
    ∃ K : Set (Z → Time → ℕ × ℝ), MeasurableSet K ∧
      (∀ᵐ ω ∂X.law, Fail (field X ω).1 (field X ω).2 →
        boxInput Prod.fst Prod.snd Z A B (field X ω) ∈ K) ∧
      X.law {ω | boxInput Prod.fst Prod.snd Z A B (field X ω) ∈ K} ≤ ε := by
  obtain ⟨T,aT,hT,X',e,eN,eB,hv⟩ := nice_part X
    (P := fun ω => good (X.N ω) ∧ NicePath A (field X ω).1 (field X ω).2)
    ((Graphical.depth_and_good X.clocks.1).2.and (field_nice X A))
  have ef (ω : T) : field X' ω = field X ω := field_eq e (eN ω) (eB ω)
  have g (ω : T) : good (X'.N ω) := by rw [eN]; exact (hT ω ω.2).1
  have np (ω : T) : NicePath A (field X' ω).1 (field X' ω).2 := by rw [ef]; exact (hT ω ω.2).2
  let box : T → (Z → Time → ℕ × ℝ) := fun ω => boxInput Prod.fst Prod.snd Z A B (field X' ω)
  have mb : Measurable box := field_box_meas X' Z A B
  obtain ⟨K,⟨K₀,mK₀,rfl⟩,sub,le⟩ := @coarse_event.{v} Z A B T T _
    (MeasurableSpace.comap box inferInstance) X' id (measurable_id'' mb.comap_le) X'.N X'.B
    g g (fun _ => rfl) (fun _ => rfl) hAB (comap_measurable box) np np Fail Bad ε
    (fun U _ Q hQ => bound U Q (hQ.trans e)) move
  refine ⟨K₀,mK₀,?_,?_⟩
  · filter_upwards [aT] with ω hω hF
    have := sub ⟨ω,hω⟩ (by
      change Fail (field X' ⟨ω,hω⟩).1 (field X' ⟨ω,hω⟩).2
      rwa [ef])
    change boxInput Prod.fst Prod.snd Z A B (field X' ⟨ω,hω⟩) ∈ K₀ at this
    rwa [ef] at this
  · have m := field_box_meas X Z A B mK₀
    change X.law ((fun ω => boxInput Prod.fst Prod.snd Z A B (field X ω)) ⁻¹' K₀) ≤ ε
    rw [← hv.measure_preimage m.nullMeasurableSet]
    refine (measure_mono fun ω hω => ?_).trans le
    change boxInput Prod.fst Prod.snd Z A B (field X' ω) ∈ K₀
    rw [ef]
    exact hω

/-- The same event serves every diagram with the fraction of X. -/
theorem box_event_every {S : Type v} [MeasurableSpace S] (X : Diagram S) (Z : Set ℤ)
    (hAB : A ≤ B) {Fail Bad : Counts → Noise → Prop} {ε : ℝ≥0∞}
    (bound : ∀ (T : Type v) [MeasurableSpace T] (Q : Diagram T), Q.α = X.α →
      Q.law {ω | Bad (eClocks Q ω) (sNoise Q ω)} ≤ ε)
    (move : ∀ (n m : Counts) (w u : Noise), good n → good m → (∀ i, IsCadlag (w i)) →
      (∀ i, IsCadlag (u i)) → SameInBox Z A B n m w u → Fail n w → Bad m u) :
    ∃ K : Set (Z → Time → ℕ × ℝ), MeasurableSet K ∧
      fieldLaw X {p | boxInput Prod.fst Prod.snd Z A B p ∈ K} ≤ ε ∧
      EveryField X fun p => boxInput Prod.fst Prod.snd Z A B p ∉ K → ¬ Fail p.1 p.2 := by
  obtain ⟨S₀,_,X₀,e,h⟩ := canonical X
  obtain ⟨K,mK,sub,le⟩ := box_event X₀ Z hAB (Fail := Fail) (Bad := Bad) (ε := ε)
    (fun T _ Q hQ => bound T Q (hQ.trans e)) move
  refine ⟨K,mK,?_,fun T _ Y hY => ?_⟩
  · rw [← law_same e]
    have m : Measurable (boxInput (Prod.fst : Counts × Noise → Counts) Prod.snd Z A B) := by
      refine Measurable.of_eval fun z => Measurable.of_eval fun t => ?_
      have v (t : Time) : Measurable fun p : Counts × Noise => p.1 z t := by fun_prop
      have w (t : Time) : Measurable fun p : Counts × Noise => p.2 z t := by fun_prop
      exact ((v _).sub (v _)).prodMk ((w _).sub (w _))
    change (X₀.law.map (field X₀)) (boxInput Prod.fst Prod.snd Z A B ⁻¹' K) ≤ ε
    rw [Measure.map_apply (given_field_meas X₀) (m mK)]
    exact le
  · obtain ⟨f,hf,he⟩ := h T Y hY
    filter_upwards [hf.quasiMeasurePreserving.ae sub, he] with ω h1 h2 hK hF
    rw [h2] at h1
    exact hK (h1 hF)

end Event

/-! ### The second test -/

/-- **The second estimate of L:mix-n-f08**, with constants from the rate alone. The box may be any
row of at least B l sites on each side. -/
theorem return_second (hr : UniformStickyRate.{v}) : ∃ C B : ℝ, 1 ≤ C ∧ 1 ≤ B ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (b : ℝ), 0 < b → b ≤ 1/2 →
      stickyRate X (2*b) ≤ 8 * stickyRate X b →
        ∀ l w : ℕ, C * b^(-6:ℝ) ≤ l → w ≤ l → ∀ (R : ℝ), B * l ≤ R → ∀ (s : Time) (x₀ : ℤ),
          ∃ F₂ : Set (closeSites x₀ R → Time → ℕ × ℝ), MeasurableSet F₂ ∧
            (fieldLaw X).real {p | fieldBox x₀ R s l p ∈ F₂} ≤
              3 * Real.exp (-(1.75 * l * stickyRate X b)) ∧
            EveryField X fun p => fieldBox x₀ R s l p ∉ F₂ →
              ¬ OneFails X.d p.1 p.2 s (s + l) x₀ w (X.speed 0) (3 * (b * l)) ∧
              ¬ TwoFail X.d p.1 p.2 s (s + l) x₀ w (X.speed 0) (0.995 * (b * l)) := by
  obtain ⟨C,hC,two⟩ := two_exclusions hr
  obtain ⟨D,hD,long⟩ := long_term hr
  refine ⟨C,D+1,hC,by linarith [(Nat.cast_nonneg D : (0:ℝ) ≤ D)],
    fun S _ X b hb hb2 hd l w hl hw R hR s x₀ => ?_⟩
  have hb1 : b ≤ 1 := by linarith
  have one : (1:ℝ) ≤ l := by
    refine le_trans ?_ hl
    have := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hb hb1 (by norm_num : (-6:ℝ) ≤ 0)
    nlinarith
  have hl1 : 1 ≤ l := by exact_mod_cast one
  have hw' : (w:ℝ) ≤ l := by exact_mod_cast hw
  let Fail : Counts → Noise → Prop := fun n u =>
    OneFails X.d n u s (s + l) x₀ w (X.speed 0) (3 * (b * l)) ∨
      TwoFail X.d n u s (s + l) x₀ w (X.speed 0) (0.995 * (b * l))
  let Bad : Counts → Noise → Prop := fun n u => Fail n u ∨ LongRoute n u s (s + l) x₀ w (D*l)
  let z := l * stickyRate X b
  have bound (T : Type v) [MeasurableSpace T] (Q : Diagram T) (hQ : Q.α = X.α) :
      Q.law {ω | Bad (eClocks Q ω) (sNoise Q ω)} ≤
        ENNReal.ofReal (3 * Real.exp (-(1.75 * l * stickyRate X b))) := by
    have ed : Q.d = X.d := by unfold Diagram.d; rw [hQ]
    have es : Q.speed 0 = X.speed 0 := by rw [Diagram.speed_same Q X hQ]
    have er (b : ℝ) : stickyRate Q b = stickyRate X b := rate_same hQ b
    obtain ⟨h1,h2⟩ := two T Q b hb hb2 (by rwa [er, er]) l hl s x₀ w hw'
    have h3 := long T Q b hb hb1 l w hl1 hw s x₀
    rw [ed, es, er] at h1 h2
    rw [er] at h3
    have rate : 0 ≤ l * stickyRate X b := by
      obtain ⟨σ,a,C',y₀,-,-,ha,-,-,-,h⟩ := hr
      exact mul_nonneg (Nat.cast_nonneg _)
        ((by positivity : 0 ≤ a * b^2).trans ((h S X).2.2.2.2.1 b hb hb1).1)
    have k (r : ℝ) (hr : 1.75 ≤ r) : ENNReal.ofReal (Real.exp (-(r * l * stickyRate X b))) ≤
        ENNReal.ofReal (Real.exp (-(1.75 * l * stickyRate X b))) := by
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      nlinarith
    have e3 : ENNReal.ofReal (3 * Real.exp (-(1.75 * l * stickyRate X b))) =
        ENNReal.ofReal (Real.exp (-(1.75 * l * stickyRate X b))) +
          ENNReal.ofReal (Real.exp (-(1.75 * l * stickyRate X b))) +
          ENNReal.ofReal (Real.exp (-(1.75 * l * stickyRate X b))) := by
      have p := (Real.exp_pos (-(1.75 * l * stickyRate X b))).le
      rw [← ENNReal.ofReal_add p p, ← ENNReal.ofReal_add (add_nonneg p p) p]
      congr 1
      ring
    rw [e3]
    refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add (h1.trans (k _ (by norm_num))) (h2.trans (k _ (by norm_num))))) h3)
  have move (n m : Counts) (u u' : Noise) (hn : good n) (hm : good m)
      (hu : ∀ i, IsCadlag (u i)) (hu' : ∀ i, IsCadlag (u' i))
      (h : SameInBox (closeSites x₀ R) s (s + l) n m u u') (hF : Fail n u) : Bad m u' := by
    have near : ∀ x z : ℤ, |(x:ℝ) - x₀| ≤ (w:ℝ) → |z - x| ≤ ((D*l : ℕ) : ℤ) →
        z ∈ closeSites x₀ R := by
      intro x z hx hz
      have hz' : |(z:ℝ) - x| ≤ D * l := by exact_mod_cast hz
      change |(z:ℝ) - x₀| ≤ R
      have := abs_sub_le (z:ℝ) x x₀
      nlinarith
    rcases hF with p | p
    · exact (one_moves h hn.1 hm.1 hu hu' near p).imp Or.inl id
    · exact (two_moves h hn.1 hm.1 hu hu' near p).imp Or.inr id
  obtain ⟨K,mK,le,good'⟩ := box_event_every X (closeSites x₀ R)
    (show s ≤ s + (l:Time) from le_self_add) bound move
  refine ⟨K,mK,?_,fun T _ Y hY => ?_⟩
  · exact ENNReal.toReal_le_of_le_ofReal (by positivity) le
  · filter_upwards [good' T Y hY] with ω hω hK
    exact not_or.mp (hω hK)

end TetrominoDeposition.Mix
