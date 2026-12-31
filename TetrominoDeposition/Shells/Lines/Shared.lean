/-
Le Chen. A strip taken from one clock and exteriors taken from others. Such systems
satisfy Coupled at the actual law, for every joint law of the exteriors. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.LinesTarget
public import TetrominoDeposition.Shells.Insertion.Proof
public import TetrominoDeposition.Shells.Insertion.SplitSamples
public import TetrominoDeposition.Cell.PairExchange

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag stored)
open Diameter (Region)
open Insertion Insertion.Split

variable {read : Reader} {X Y : AxisZ} {t : ℝ}

/-- A window of times and sites about the origin. -/
def win (n : ℕ) : Band := ⟨2*(n+1:ℝ),Finset.Icc (-(n+1:ℤ)) (n+1)⟩

def corner (n : ℕ) : Origin := (-(n+1:ℝ),0)

theorem win_pos (n : ℕ) : 0 < (win n).span := by unfold win; positivity

theorem in_win (t : ℝ) (i : ℤ) : ∃ n, Inside (win n) (corner n) t i := by
  obtain ⟨n,hn⟩ := exists_nat_ge (max |t| |(i:ℝ)|)
  have h₁ := abs_le.mp ((le_max_left _ _).trans hn)
  have h₂ : |i| ≤ (n:ℤ) := by exact_mod_cast (le_max_right _ _).trans hn
  have h₃ := abs_le.mp h₂
  refine ⟨n,⟨?_,?_⟩,?_⟩
  · change -(n+1:ℝ) < t; linarith
  · change t < -(n+1:ℝ)+2*(n+1:ℝ); linarith
  · exact Finset.mem_Icc.mpr ⟨by change -(n+1:ℤ) ≤ i-0; omega,by change i-0 ≤ (n+1:ℤ); omega⟩

/-- The launches of Y in a window are added to X. -/
def planted (read : Reader) (n : ℕ) (X Y : AxisZ) : AxisZ :=
  update (fun _ : Unit => corner n) {()} X (fun _ => read (win n) (corner n) Y)

/-- No common launch time, as a test at rational times. -/
def Free (read : Reader) (X Y : AxisZ) : Prop := ∀ n, SimpleCounts (planted read n X Y)

/-- No launch at time t, as a test on the points read in the windows. -/
def Still (read : Reader) (t : ℝ) (X : AxisZ) : Prop :=
  ∀ n, Avoids (corner n) t (read (win n) (corner n) X)

theorem still_iff (he : Extraction read) (hx : RegularAxis X) :
    Still read t X ↔ ∀ z, ¬ Launch X t z := by
  constructor
  · intro h z hz
    obtain ⟨n,hn⟩ := in_win t z.1
    exact h n z ((added_read he (win_pos n) hx _ t z).mpr ⟨hn,hz⟩)
  · intro h n z hz
    exact h z ((added_read he (win_pos n) hx _ t z).mp hz).2

theorem free_iff (he : Extraction read) (hx : RegularAxis X) (hy : RegularAxis Y) :
    Free read X Y ↔ ∀ t z w, Launch X t z → ¬ Launch Y t w := by
  constructor
  · intro h t z w hz hw
    obtain ⟨n,hn⟩ := in_win t w.1
    have ht : t ≠ 0 := by rintro rfl; exact Selected.zero_quiet _ _ hw
    exact (simple_update hx (h n) (Finset.mem_singleton_self _) ht
      ((added_read he (win_pos n) hy _ t w).mpr ⟨hn,hw⟩)).1 z hz
  · intro h n
    have hp := ((he (win n) (win_pos n)).2 (corner n) Y hy).1
    refine simple_regular (plant_collection (r := fun _ => ⟨win n,univ⟩) hx (fun _ => hp) ?_).1
    intro i _ t z hz
    obtain ⟨hi,hl⟩ := (added_read he (win_pos n) hy _ t z).mp hz
    refine ⟨by rintro rfl; exact Selected.zero_quiet _ _ hl,hi,fun w hw => h t w z hw hl,?_⟩
    intro j _ w hw
    have ht := proper_tag hp hz hw
    have h₁ : z.1-(corner n).2 = w.1-(corner n).2 := (Prod.ext_iff.mp ht).1
    have h₂ : z.2 = w.2 := (Prod.ext_iff.mp ht).2
    exact ⟨Subsingleton.elim _ _,Prod.ext (by omega) h₂⟩

/-- X can replace Y in the box. -/
def Fits (read : Reader) (b : Band) (o : Origin) (X Y : AxisZ) : Prop :=
  Free read Y X ∧ (Still read o.1 X ∧ Still read (o.1+b.span) X) ∧
    Still read o.1 Y ∧ Still read (o.1+b.span) Y

theorem still_meas (he : Extraction read) (t : ℝ) : MeasurableSet {X | Still read t X} :=
  Graphical.test_forall fun n => (avoids_meas _ _).preimage (read_meas he (win_pos n) _)

theorem free_meas (he : Extraction read) :
    MeasurableSet {w : AxisZ × AxisZ | Free read w.1 w.2} := by
  refine Graphical.test_forall fun n => simple_meas.preimage (f := fun w : AxisZ × AxisZ =>
    planted read n w.1 w.2) ?_
  have h : Measurable (fun w : AxisZ × AxisZ => ((fun _ : Unit => corner n),w.1,
      fun _ : Unit => read (win n) (corner n) w.2)) :=
    measurable_const.prodMk (measurable_fst.prodMk (Measurable.of_eval fun _ =>
      (read_meas he (win_pos n) _).comp measurable_snd))
  exact (update_meas ({()} : Finset Unit)).comp h

variable {b : Band} {o : Origin}

theorem fits_meas (he : Extraction read) :
    MeasurableSet {w : AxisZ × AxisZ | Fits read b o w.1 w.2} :=
  ((free_meas he).preimage measurable_swap).inter
    ((((still_meas he _).preimage measurable_fst).inter ((still_meas he _).preimage measurable_fst)).inter
      (((still_meas he _).preimage measurable_snd).inter ((still_meas he _).preimage measurable_snd)))

private theorem jump_launch {e : Bool} {s : Graphical.Time} {z : Tag}
    (h : Selected.HalfJump (side X e) s z) :
    Launch X (if e then (s:ℝ) else -(s:ℝ)) z := by
  have hs : (0:ℝ) < s := h.1
  have hd : dir e (if e then (s:ℝ) else -(s:ℝ)) = s := by cases e <;> simp [dir]
  rw [launch_side (hd ▸ hs),hd,Real.toNNReal_coe]
  exact h

theorem Fits.regular (he : Extraction read) (hb : 0 < b.span) (hx : RegularAxis X)
    (hy : RegularAxis Y) (h : Fits read b o X Y) :
    RegularAxis (swapped b o (Y,X)) ∧ Exchange b o Y X (swapped b o (Y,X)) := by
  obtain ⟨hf,⟨h₁,h₂⟩,h₃,h₄⟩ := h
  refine swapped_exchange hb (fun e => ⟨mesh_good hy e,mesh_good hx e,fun t z w hz hw => ?_⟩) ?_ ?_
  · exact (free_iff he hy hx).mp hf _ z w (jump_launch hz) (jump_launch hw)
  · rintro t (rfl|rfl)
    · exact (still_iff he hy).mp h₃
    · exact (still_iff he hy).mp h₄
  · rintro t (rfl|rfl)
    · exact (still_iff he hx).mp h₁
    · exact (still_iff he hx).mp h₂

/-- The region of the box, with its two faces. -/
def strip (b : Band) (o : Origin) : Region := ⟨o.1,o.1+b.span,{i | i-o.2 ∈ b.sites}⟩

theorem Fits.agree (he : Extraction read) (hb : 0 < b.span) (hx : RegularAxis X)
    (hy : RegularAxis Y) (h : Fits read b o X Y) :
    Agree (strip b o) (swapped b o (Y,X)) X ∧ AgreeOff (strip b o) (swapped b o (Y,X)) Y := by
  have hs := (h.regular he hb hx hy).2
  obtain ⟨_,⟨h₁,h₂⟩,h₃,h₄⟩ := h
  constructor
  · intro t ht z hz
    by_cases hi : Inside b o t z.1
    · exact (hs t z).1 hi
    · have hf : t = o.1 ∨ t = o.1+b.span := by
        by_contra hn
        obtain ⟨k₁,k₂⟩ := not_or.mp hn
        exact hi ⟨⟨ht.1.lt_of_ne (Ne.symm k₁),ht.2.lt_of_ne k₂⟩,hz⟩
      rw [(hs t z).2 hi]
      rcases hf with rfl|rfl
      · exact iff_of_false ((still_iff he hy).mp h₃ z) ((still_iff he hx).mp h₁ z)
      · exact iff_of_false ((still_iff he hy).mp h₄ z) ((still_iff he hx).mp h₂ z)
  · intro t z hz
    exact (hs t z).2 fun hi => hz ⟨Ioo_subset_Icc_self hi.1,hi.2⟩

open scoped Classical in
/-- The clock with the launches of X in the box and those of Y elsewhere. -/
def join (read : Reader) (b : Band) (o : Origin) (X Y : Clock) : Clock :=
  if h : RegularAxis (swapped b o (Y.1,X.1)) ∧ Fits read b o X.1 Y.1 then ⟨_,h.1⟩ else Y

theorem join_val (he : Extraction read) (hb : 0 < b.span) (X Y : Clock) :
    (Fits read b o X.1 Y.1 → (join read b o X Y).1 = swapped b o (Y.1,X.1)) ∧
      (¬ Fits read b o X.1 Y.1 → join read b o X Y = Y) := by
  constructor
  · intro h
    rw [join,dite_eq_left ⟨(h.regular he hb X.2 Y.2).1,h⟩]
  · intro h
    rw [join,dite_eq_right fun hh => h hh.2]

theorem swapped_meas (b : Band) (o : Origin) : Measurable (swapped b o) := by
  have h (e : Bool) := measurable_fst.comp (Selected.patchChain_meas (cuts b o e))
  exact ((h true).comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
    ((h false).comp (measurable_fst.snd.prodMk measurable_snd.snd))

theorem join_meas (he : Extraction read) (hb : 0 < b.span) :
    Measurable (uncurry (join read b o)) := by
  classical
  have hv : Measurable (fun w : Clock × Clock => (w.1.1,w.2.1)) :=
    measurable_subtypeVal.prodMap measurable_subtypeVal
  refine measurable_comap_iff.mpr ?_
  have hh : Subtype.val ∘ uncurry (join read b o) = fun w : Clock × Clock =>
      if Fits read b o w.1.1 w.2.1 then swapped b o (w.2.1,w.1.1) else w.2.1 := by
    funext w
    by_cases h : Fits read b o w.1.1 w.2.1
    · rw [ite_eq_left h]
      exact (join_val he hb w.1 w.2).1 h
    · rw [ite_eq_right h]
      exact congrArg Subtype.val ((join_val he hb w.1 w.2).2 h)
  rw [hh]
  exact Measurable.ite ((fits_meas he).preimage hv)
    ((swapped_meas b o).comp (hv.snd.prodMk hv.fst)) hv.snd

/-- A law on the regular records is determined by its image. -/
theorem clock_law {θ θ' : Measure Clock} (h : θ.map Subtype.val = θ'.map Subtype.val) :
    θ = θ' := by
  refine Measure.ext fun A hA => ?_
  obtain ⟨B,hB,rfl⟩ := hA
  rw [← Measure.map_apply measurable_subtypeVal hB,h,
    Measure.map_apply measurable_subtypeVal hB]

/-- An almost surely regular record has a law on the regular records. -/
theorem clock_exists {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → AxisZ} (hf : Measurable f) (hr : ∀ᵐ w ∂P, RegularAxis (f w)) :
    ∃ θ : Measure Clock, IsProbabilityMeasure θ ∧ θ.map Subtype.val = P.map f := by
  classical
  obtain ⟨w₀,h₀⟩ := hr.exists
  obtain ⟨A,hs,hA,hm⟩ := exists_measurable_superset_of_null (ae_iff.mp hr)
  have hc (w) (h : w ∉ A) : RegularAxis (f w) := by
    by_contra hn
    exact h (hs hn)
  let g : Ω → Clock := fun w => if h : w ∈ A then ⟨f w₀,h₀⟩ else ⟨f w,hc w h⟩
  have hg : Subtype.val ∘ g = fun w => if w ∈ A then f w₀ else f w := by
    funext w
    by_cases h : w ∈ A <;> simp [g,h]
  have hgm : Measurable g := by
    refine measurable_comap_iff.mpr ?_
    rw [hg]
    exact Measurable.ite hA measurable_const hf
  refine ⟨P.map g,(Measure.isProbabilityMeasure_map_iff hgm.aemeasurable).mpr inferInstance,?_⟩
  rw [Measure.map_map measurable_subtypeVal hgm,hg]
  refine Measure.map_congr ?_
  have h₁ : ∀ᵐ w ∂P, w ∉ A := measure_eq_zero_iff_ae_notMem.mp hm
  filter_upwards [h₁] with w hw using ite_eq_right hw

section Law

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Graphical.Counts} {B : Ω → Cell.Bits} {α : unitInterval} {θ : Measure Clock}

theorem fits_ae (h : MarkedClocks α P N B) (he : Extraction read) (b : Band) (o : Origin)
    (hθ : θ.map Subtype.val = (P.prod P).map (Prod.map (stored N B) (stored N B))) :
    ∀ᵐ w ∂θ.prod θ, Fits read b o w.1.1 w.2.1 := by
  let f := Prod.map (stored N B) (stored N B)
  have hf : Measurable f := (Cell.stored_meas h).prodMap (Cell.stored_meas h)
  have hm := fits_meas (b := b) (o := o) he
  have : IsProbabilityMeasure ((P.prod P).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure θ :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable).mp
      (hθ ▸ this)
  have hq := (Cell.pair_by_side P P P P).quasiMeasurePreserving
  have ht := Selected.safe_pair_ae h
  have hl := silent_ae h b o
  have h₁ : ∀ᵐ w ∂(P.prod P).prod (P.prod P), Fits read b o (f w.1) (f w.2) := by
    filter_upwards [hq.ae (Measure.quasiMeasurePreserving_fst.ae ht),
      hq.ae (Measure.quasiMeasurePreserving_snd.ae ht),
      Measure.quasiMeasurePreserving_fst.ae hl,Measure.quasiMeasurePreserving_snd.ae hl]
      with w hp hn hx hy
    have rx : RegularAxis (f w.1) := hp.1.axis hn.1
    have ry : RegularAxis (f w.2) := hp.2.1.axis hn.2.1
    refine ⟨(free_iff he ry rx).mpr fun t z v hz hv => ?_,
      ⟨(still_iff he rx).mpr (hx _ (.inl rfl)),(still_iff he rx).mpr (hx _ (.inr rfl))⟩,
      (still_iff he ry).mpr (hy _ (.inl rfl)),(still_iff he ry).mpr (hy _ (.inr rfl))⟩
    have h0 : t ≠ 0 := by rintro rfl; exact Selected.zero_quiet _ _ hz
    rcases h0.lt_or_gt with hs | hs
    · have hd : 0 < dir false t := neg_pos.mpr hs
      exact hn.2.2 _ _ _ ((launch_side hd _ _).mp hv) ((launch_side hd _ _).mp hz)
    · have hd : 0 < dir true t := hs
      exact hp.2.2 _ _ _ ((launch_side hd _ _).mp hv) ((launch_side hd _ _).mp hz)
  have h₂ : (θ.prod θ).map (Prod.map Subtype.val Subtype.val) =
      ((P.prod P).prod (P.prod P)).map (Prod.map f f) := by
    rw [← Measure.map_prod_map _ _ measurable_subtypeVal measurable_subtypeVal,hθ,
      Measure.map_prod_map _ _ hf hf]
  have h₃ := (ae_map_iff (hf.prodMap hf).aemeasurable hm).mpr h₁
  rw [← h₂] at h₃
  exact ae_of_ae_map (measurable_subtypeVal.prodMap measurable_subtypeVal).aemeasurable h₃

theorem join_law (h : MarkedClocks α P N B) (he : Extraction read) {b : Band}
    (hb : 0 < b.span) (o : Origin)
    (hθ : θ.map Subtype.val = (P.prod P).map (Prod.map (stored N B) (stored N B))) :
    (θ.prod θ).map (uncurry (join read b o)) = θ := by
  have hs := Cell.stored_meas h
  have hf := hs.prodMap hs
  have hμ : (P.prod P).map (Prod.map (stored N B) (stored N B)) =
      (P.map (stored N B)).prod (P.map (stored N B)) := (Measure.map_prod_map _ _ hs hs).symm
  have : IsProbabilityMeasure (P.map (stored N B)) := Cell.stored_prob h
  have : IsProbabilityMeasure θ :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable).mp
      (by rw [hθ,hμ]; infer_instance)
  have hv := (measurable_subtypeVal (p := RegularAxis)).prodMap
    (measurable_subtypeVal (p := RegularAxis))
  refine clock_law ?_
  rw [Measure.map_map measurable_subtypeVal (join_meas he hb)]
  have h₁ : Subtype.val ∘ uncurry (join read b o) =ᵐ[θ.prod θ]
      (swapped b o ∘ Prod.swap) ∘ Prod.map Subtype.val Subtype.val := by
    filter_upwards [fits_ae h he b o hθ] with w hw using (join_val he hb w.1 w.2).1 hw
  rw [Measure.map_congr h₁,← Measure.map_map ((swapped_meas b o).comp measurable_swap) hv,
    ← Measure.map_prod_map _ _ measurable_subtypeVal measurable_subtypeVal,hθ,hμ]
  exact ((swapped_law h b o).comp Measure.measurePreserving_swap).map_eq

/-- A strip from one clock and exteriors with any joint law, each with the law of a
clock and all independent of the strip, form a coupled family. -/
theorem shared (h : MarkedClocks α P N B) (he : Extraction read) {b : Band}
    (hb : 0 < b.span) (o : Origin) [IsProbabilityMeasure θ]
    (hθ : θ.map Subtype.val = (P.prod P).map (Prod.map (stored N B) (stored N B)))
    {ι Y : Type} [Countable ι] [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {E : Y → ι → Clock} (hE : Measurable E) (hν : ∀ i, ν.map (fun y => E y i) = θ) :
    Coupled ((θ.prod ν).map fun w i => join read b o w.1 (E w.2 i))
      ((P.prod P).map (Prod.map (stored N B) (stored N B))) (strip b o) := by
  have hi (i : ι) : Measurable (fun y => E y i) := hE.eval
  have hj : Measurable (fun (w : Clock × Y) i => join read b o w.1 (E w.2 i)) :=
    Measurable.of_eval fun i => (join_meas he hb).comp
      (measurable_fst.prodMk ((hi i).comp measurable_snd))
  have hp (i : ι) : (θ.prod ν).map (Prod.map id fun y => E y i) = θ.prod θ := by
    rw [← Measure.map_prod_map _ _ measurable_id (hi i),Measure.map_id,hν]
  refine ⟨fun i => ?_,θ,inferInstance,Y,inferInstance,ν,inferInstance,_,E,hθ,hj,hE,rfl,?_⟩
  · have hv : Measurable (fun Z : ι → Clock => (Z i).1) :=
      measurable_subtypeVal.comp (measurable_pi_apply i)
    rw [Measure.map_map hv hj]
    change (θ.prod ν).map (Subtype.val ∘ uncurry (join read b o) ∘
      Prod.map id fun y => E y i) = _
    rw [← Measure.map_map measurable_subtypeVal
      ((join_meas he hb).comp (measurable_id.prodMap (hi i))),
      ← Measure.map_map (join_meas he hb) (measurable_id.prodMap (hi i)),hp,
      join_law h he hb o hθ,hθ]
  · refine ae_all_iff.mpr fun i => ?_
    have h₁ := fits_ae h he b o hθ
    rw [← hp i] at h₁
    filter_upwards [ae_of_ae_map (measurable_id.prodMap (hi i)).aemeasurable h₁] with w hw
    have hw : Fits read b o w.1.1 (E w.2 i).1 := hw
    rw [(join_val he hb _ _).1 hw]
    exact hw.agree he hb w.1.2 (E w.2 i).2

end Law

end TetrominoDeposition.Shells.Lines
