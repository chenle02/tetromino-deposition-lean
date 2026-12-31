/-
Le Chen. Proof of `SwapLaw`: on two copies of a diagram, the clock field with
one box redrawn is again a diagram with the same law, and on the sticky clock it reads as
`swapCounts` and `swapNoise`. The law is `redraw_law` of the library, moved to counts and marks.
-/
module

public import TetrominoDeposition.Mix.CutSwapTarget
public import TetrominoDeposition.Mix.SlabSwap
public import TetrominoDeposition.Mix.MedianModel
public import TetrominoDeposition.Cell.SlabRedrawReal
public import TetrominoDeposition.Cell.FilmTransfer
public import TetrominoDeposition.Cell.ReadBack

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Mix

open Graphical (Counts Time good regular)
open Ages (Diagram)
open Cell (Bits ClockField clocksOf clocks_meas fieldOf markOf markOf_meas SitePaths field_sites)
open Cell.Competition (countsOf countsOf_meas countsOf_field)
open Cell.BoxRedraw (redraw redraw_meas redraw_law redraw_on redraw_off)

universe v

/-- Clocks and marks with the law of marked clocks, and with paths, are marked clocks. -/
lemma marked_same {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q] {α : unitInterval}
    {N : Ω → Counts} {B : Ω → Bits} {N' : S → Counts} {B' : S → Bits}
    (hc : MarkedClocks α P N B) (mN : Measurable N') (mB : Measurable B')
    (hp : ∀ᵐ ω ∂Q, ∀ i, N' ω i 0 = 0 ∧ Monotone (N' ω i) ∧ IsCadlag (N' ω i))
    (he : IdentDistrib (fun ω => (N ω,B ω)) (fun ω => (N' ω,B' ω)) P Q) :
    MarkedClocks α Q N' B' := by
  have hN : IdentDistrib N N' P Q := he.comp measurable_fst
  have hB : IdentDistrib B B' P Q := he.comp measurable_snd
  obtain ⟨⟨mn,_,hi,hj,hl⟩,mb,hb,hu,hv⟩ := hc
  refine ⟨⟨mN,hp,
    Cell.Chord.carry_independence mn mN hN (fun i f => f i) (fun _ => measurable_pi_apply _) hi,
    ?_,?_⟩,mB,?_,Cell.Chord.carry_independence mb mB hB (fun i f => f i)
      (fun _ => measurable_pi_apply _) hu,fun i => (hB.comp (measurable_pi_apply i)).hasLaw (hv i)⟩
  · intro i n t ht
    exact Cell.Chord.carry_independence mn mN hN
      (fun j : Fin n => fun f => f i (t j.succ) - f i (t j.castSucc))
      (fun _ => by fun_prop) (hj i n t ht)
  · intro i s t hst
    have h : Measurable (fun f : Counts => f i t - f i s) := by fun_prop
    exact (hN.comp h).hasLaw (hl i s t hst)
  apply (indepFun_iff_map_prod_eq_prod_map_map mN.aemeasurable mB.aemeasurable).mpr
  rw [← he.map_eq,← hN.map_eq,← hB.map_eq]
  exact hb.map_prod_eq_prod_map_map mn.aemeasurable mb.aemeasurable

section Field

variable {S : Type v} [MeasurableSpace S] (X : Diagram S) (Z : Set ℤ) {A B : Time}

lemma physical_mono {s t : Time} (h : s ≤ t) : X.physical s ≤ X.physical t :=
  Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right (NNReal.coe_le_coe.2 h) X.pos.le)

/-- The clock field of the first copy, with the box Z × (A,B] in sticky time from the second. -/
def swapField (A B : Time) (p : S × S) : ClockField :=
  redraw Z (X.physical A) (X.physical B) (clocksOf X.N X.B p.1) (clocksOf X.N X.B p.2)

lemma swapField_meas (A B : Time) : Measurable (swapField X Z A B) :=
  have m := clocks_meas X.clocks
  (redraw_meas _ _ _).comp ((m.comp measurable_fst).prodMk (m.comp measurable_snd))

lemma swapField_law (h : A ≤ B) :
    (X.law.prod X.law).map (swapField X Z A B) = X.law.map (clocksOf X.N X.B) :=
  redraw_law X.clocks Z (physical_mono X h)

/-- Counts and marks are read back from the field. -/
lemma field_back : ∀ᵐ ω ∂X.law, countsOf (clocksOf X.N X.B ω) = X.N ω ∧
    markOf (clocksOf X.N X.B ω) = X.B ω := by
  filter_upwards [Cell.search_event X.clocks.1, Cell.sites_unbounded X.clocks.1] with ω h₁ h₂
  refine ⟨countsOf_field h₁.1.1 _,?_⟩
  funext ⟨i,k⟩
  obtain ⟨t,ht⟩ := h₂ i k
  exact Cell.markOf_field h₁.1.1 _ ht

lemma swap_ident (h : A ≤ B) : IdentDistrib (fun ω => (X.N ω,X.B ω))
    (fun p => (countsOf (swapField X Z A B p),markOf (swapField X Z A B p)))
    X.law (X.law.prod X.law) := by
  have mg : Measurable fun x : ClockField => (countsOf x,markOf x) :=
    countsOf_meas.prodMk markOf_meas
  refine ⟨(X.clocks.1.1.prodMk X.clocks.2.1).aemeasurable,
    (mg.comp (swapField_meas X Z A B)).aemeasurable,?_⟩
  change _ = (X.law.prod X.law).map ((fun x : ClockField => (countsOf x,markOf x)) ∘
    swapField X Z A B)
  rw [← Measure.map_map mg (swapField_meas X Z A B), swapField_law X Z h,
    Measure.map_map mg (clocks_meas X.clocks)]
  refine Measure.map_congr ?_
  filter_upwards [field_back X] with ω hω
  exact (Prod.ext hω.1 hω.2).symm

/-- The redrawn field is that of good counts. -/
lemma swap_real (h : A ≤ B) : ∀ᵐ p ∂(X.law.prod X.law), good (countsOf (swapField X Z A B p)) ∧
    fieldOf (countsOf (swapField X Z A B p)) (markOf (swapField X Z A B p)) =
      swapField X Z A B p := by
  filter_upwards [Cell.Slab.redraw_real X.clocks Z (physical_mono X h) 0] with p hp
  obtain ⟨n,b,hn,-,e⟩ := hp
  change swapField X Z A B p = fieldOf n b at e
  rw [e, countsOf_field hn.1]
  refine ⟨hn,?_⟩
  have k := Cell.Slab.reread_field hn.1 b
  rwa [Cell.Slab.reread, countsOf_field hn.1] at k

/-- The diagram of the redrawn field, on the pairs of points. -/
def swapDiagram (h : A ≤ B) : Diagram (S × S) where
  α := X.α
  pos := X.pos
  law := X.law.prod X.law
  prob := inferInstance
  N p := countsOf (swapField X Z A B p)
  B p := markOf (swapField X Z A B p)
  clocks := by
    refine marked_same X.clocks (countsOf_meas.comp (swapField_meas X Z A B))
      (markOf_meas.comp (swapField_meas X Z A B)) ?_ (swap_ident X Z h)
    filter_upwards [swap_real X Z h] with p hp i
    exact ⟨(hp.1.1 i).1,(hp.1.1 i).2.1,(hp.1.1 i).2.2.1⟩

end Field

/-- The redrawn field on an increasing clock φ, with the clamped time and no subtraction. -/
lemma redraw_clamp {φ : Time → Time} (hφ : Monotone φ) {Z : Set ℤ} {A B : Time} (h : A ≤ B)
    {x y : ClockField} (hx : SitePaths x) (hy : SitePaths y) {p : Cell.Tag} (hp : p.1 ∈ Z)
    (t : Time) :
    redraw Z (φ A) (φ B) x y p (φ t) + x p (φ (clampTime A B t)) + y p (φ A) =
      x p (φ t) + y p (φ (clampTime A B t)) + x p (φ A) := by
  have hAB := hφ h
  rw [redraw_on hAB (hx p).1 hp]
  rcases le_total t A with ht | ht
  · have k := hφ ht
    rw [clamp_below h ht, min_eq_left k, min_eq_left (k.trans hAB), max_eq_left k,
      max_eq_right (k.trans hAB)]
    omega
  rcases le_total t B with hb | hb
  · have k := hφ ht
    have k' := hφ hb
    have e : clampTime A B t = t := by rw [clampTime, max_eq_right ht, min_eq_left hb]
    rw [e, min_eq_right k, min_eq_left k', max_eq_right k, max_eq_right k']
    have := (hy p).2.1 k
    omega
  · have k := hφ hb
    rw [clamp_above hb, min_eq_right (hAB.trans k), min_eq_right k, max_eq_right hAB,
      max_eq_left k]
    have := (hx p).2.1 k
    have := (hy p).2.1 hAB
    omega

/-- On the sticky clock the redrawn field reads as the replaced clocks and noise. -/
lemma swap_reads {S : Type v} [MeasurableSpace S] (X : Diagram S) (Z : Set ℤ) {A B : Time}
    (h : A ≤ B) : ∀ᵐ p ∂(X.law.prod X.law),
      eClocks (swapDiagram X Z h) p = swapCounts Z A B (eClocks X p.1) (eClocks X p.2) ∧
      sNoise (swapDiagram X Z h) p = swapNoise Z A B (sNoise X p.1) (sNoise X p.2) := by
  have g := Cell.search_event X.clocks.1
  filter_upwards [swap_real X Z h, Measure.quasiMeasurePreserving_fst.ae g,
    Measure.quasiMeasurePreserving_snd.ae g] with p hp h₁ h₂
  have hx : SitePaths (clocksOf X.N X.B p.1) := field_sites h₁.1.1 _
  have hy : SitePaths (clocksOf X.N X.B p.2) := field_sites h₂.1.1 _
  have hφ : Monotone fun t : Time => X.physical t := fun _ _ k => physical_mono X k
  have read (e : Bool) (z : ℤ) (s : Time) : Cell.stream e ((swapDiagram X Z h).N p)
      ((swapDiagram X Z h).B p) z s = swapField X Z A B p (z,e) s :=
    congrFun (congrFun hp.2 (z,e)) s
  constructor
  · funext z t
    change Cell.stream true _ _ z (X.physical t) = _
    rw [read]
    by_cases hz : z ∈ Z
    · have k := redraw_clamp hφ h hx hy (p := (z,true)) hz t
      have k₁ := (hy (z,true)).2.1 (hφ (show A ≤ clampTime A B t from
        le_min (le_max_left _ _) h))
      have k₂ := (hx (z,true)).2.1 (hφ (show A ≤ clampTime A B t from
        le_min (le_max_left _ _) h))
      simp only [swapCounts, hz, ite_true]
      change redraw Z (X.physical A) (X.physical B) (clocksOf X.N X.B p.1) (clocksOf X.N X.B p.2)
        (z,true) (X.physical t) = clocksOf X.N X.B p.1 (z,true) (X.physical t) +
          (clocksOf X.N X.B p.2 (z,true) (X.physical (clampTime A B t)) -
            clocksOf X.N X.B p.2 (z,true) (X.physical A)) -
          (clocksOf X.N X.B p.1 (z,true) (X.physical (clampTime A B t)) -
            clocksOf X.N X.B p.1 (z,true) (X.physical A))
      dsimp only at k k₁ k₂
      omega
    · simp only [swapCounts, hz, ite_false]
      exact redraw_off (hx (z,true)).1 hz _ _
  · funext z t
    change X.d * (Cell.stream false _ _ z (X.physical t) : ℝ) - X.drift * t = _
    rw [read]
    by_cases hz : z ∈ Z
    · have k := congrArg (Nat.cast (R := ℝ)) (redraw_clamp hφ h hx hy (p := (z,false)) hz t)
      push_cast at k
      simp only [swapNoise, hz, ite_true]
      change X.d * (redraw Z (X.physical A) (X.physical B) (clocksOf X.N X.B p.1)
          (clocksOf X.N X.B p.2) (z,false) (X.physical t) : ℝ) - X.drift * t =
        (X.d * (clocksOf X.N X.B p.1 (z,false) (X.physical t) : ℝ) - X.drift * t) +
          ((X.d * (clocksOf X.N X.B p.2 (z,false) (X.physical (clampTime A B t)) : ℝ) -
              X.drift * clampTime A B t) -
            (X.d * (clocksOf X.N X.B p.2 (z,false) (X.physical A) : ℝ) - X.drift * A)) -
          ((X.d * (clocksOf X.N X.B p.1 (z,false) (X.physical (clampTime A B t)) : ℝ) -
              X.drift * clampTime A B t) -
            (X.d * (clocksOf X.N X.B p.1 (z,false) (X.physical A) : ℝ) - X.drift * A))
      linear_combination X.d * k
    · simp only [swapNoise, hz, ite_false]
      change X.d * (redraw Z _ _ _ _ (z,false) _ : ℝ) - X.drift * t = _
      rw [redraw_off (hx (z,false)).1 hz]
      rfl

/-- **The replaced box keeps the law.** -/
theorem swapLaw : SwapLaw.{v} := fun _ _ X Z _ _ h =>
  ⟨swapDiagram X Z h,rfl,rfl,(swap_ident X Z h).map_eq.symm,swap_reads X Z h⟩

end TetrominoDeposition.Mix
