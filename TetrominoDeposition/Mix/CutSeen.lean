/-
Le Chen. Proof of D9 of plan (c), for L:mix-cut-radii: the film seen from another origin. For
each time s and site y there is a field made from the same two samples that has the law of the
film and is the film seen from (s, y), for almost every pair of samples. A box refilled in the
film is the moved box refilled in this field. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.CutFilled
public import TetrominoDeposition.Exchange.OptionsCuts
import TetrominoDeposition.Exchange.OperationsLaws
import TetrominoDeposition.Shells.Insertion.SplitSide

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Cell (AxisZ stored)
open Cell.Chord (Film frames flags tape)
open Exchange (SeenFrom Safe fillBox half film_shift safe_ae)
open Shells (Launch RegularAxis)

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The clocks of X as films, with a law on films under which they are marked clocks. -/
lemma film_model : ∃ (ρ : Measure Film) (f : S → Film), IsProbabilityMeasure ρ ∧
    MarkedClocks X.α ρ frames flags ∧ MeasurePreserving f X.law ρ ∧
      ∀ᵐ ω ∂X.law, half (f ω) = stored X.N X.B ω := by
  obtain ⟨f,mf,ef⟩ := Cell.Chord.film_lift X.clocks
  have hr : ∀ᵐ ω ∂X.law, (X.N ω,X.B ω) = (frames (f ω),flags (f ω)) := by
    filter_upwards [ef] with ω h
    exact Prod.ext (congrArg Prod.fst h).symm
      (congrArg (fun r : Cell.Catalogue => fun p => (r.2 p).2) h).symm
  have hp : IsProbabilityMeasure (X.law.map f) :=
    (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr inferInstance
  have mt : Measurable fun g : Film => (frames g,flags g) :=
    Cell.Chord.frames_meas.prodMk Cell.Chord.flags_meas
  refine ⟨X.law.map f,f,hp,Cell.Chord.film_marked X.clocks
    ⟨(Shell.clocks_measurable X).aemeasurable,mt.aemeasurable,?_⟩,⟨mf,rfl⟩,?_⟩
  · rw [Measure.map_map mt mf]
    exact Measure.map_congr hr
  · filter_upwards [hr] with ω h
    change Cell.storeField (Cell.fieldOf (frames (f ω)) (flags (f ω))) =
      Cell.storeField (Cell.fieldOf (X.N ω) (X.B ω))
    rw [show frames (f ω) = X.N ω from (congrArg Prod.fst h).symm,
      show flags (f ω) = X.B ω from (congrArg Prod.snd h).symm]

/-- **The film seen from the origin (s, y)** is a copy of the film. -/
theorem seen_film (s : ℝ) (y : ℤ) : ∃ φ : S × S → AxisZ, FilmCopy X φ ∧
    (∀ᵐ w ∂X.law.prod X.law, SeenFrom s y (φ w) (film X w)) ∧
      ∀ᵐ q ∂(X.law.prod X.law).prod (X.law.prod X.law), Safe (φ q.1) (φ q.2) := by
  obtain ⟨ρ,f,hp,hρ,hf,he⟩ := film_model X
  obtain ⟨Φ,hΦ,hs⟩ := film_shift hρ s y
  have hh : MeasurePreserving half ρ (ρ.map half) := ⟨Cell.stored_meas hρ,rfl⟩
  have hl : ρ.map half = X.law.map (stored X.N X.B) := by
    rw [← hf.map_eq,Measure.map_map hh.measurable hf.measurable]
    exact Measure.map_congr he
  have hff := hf.prod hf
  have ht : ∀ᵐ g ∂ρ, Shells.Variables.Trace (half g) :=
    (Graphical.regular_ae hρ.1).mono fun g hg => Shells.Variables.trace_store hg (flags g)
  have := Cell.stored_prob hρ
  have : IsProbabilityMeasure (ρ.map half) := Cell.stored_prob hρ
  refine ⟨fun w => Prod.map half half (Φ (Prod.map f f w)),⟨?_,?_⟩,?_,?_⟩
  · rw [← hl]
    exact (hh.prod hh).comp (hΦ.comp hff)
  · exact (hΦ.comp hff).quasiMeasurePreserving.ae
      ((Measure.quasiMeasurePreserving_fst.ae ht).and (Measure.quasiMeasurePreserving_snd.ae ht))
  · filter_upwards [hff.quasiMeasurePreserving.ae hs,Measure.quasiMeasurePreserving_fst.ae he,
      Measure.quasiMeasurePreserving_snd.ae he] with w h h1 h2 t i e
    have e : Prod.map half half (Prod.map f f w) = film X w := Prod.ext h1 h2
    rw [e] at h
    exact (h.2 t i _).symm
  · exact ((hΦ.comp hff).prod (hΦ.comp hff)).quasiMeasurePreserving.ae (safe_ae hρ)

/-- At a fixed time almost surely nothing is launched. -/
lemma film_still (s : ℝ) : ∀ᵐ w ∂X.law.prod X.law, ∀ z, ¬ Launch (film X w) s z := by
  obtain ⟨φ,-,h,-⟩ := seen_film X s 0
  filter_upwards [h] with w hw z hz
  exact Shells.CuttingPlanarity.launch_ne_zero ((hw 0 z.1 z.2).mp (by simpa using hz)) rfl

/-- Two regular fields that never ring together. -/
lemma safe_of_launches {Y Z : AxisZ} (hY : RegularAxis Y) (hZ : RegularAxis Z)
    (h : ∀ t k m, Launch Y t k → ¬ Launch Z t m) : Safe Y Z := by
  obtain ⟨n,m,b,c,hn,hm,rfl⟩ := hY
  obtain ⟨n',m',b',c',hn',hm',rfl⟩ := hZ
  refine ⟨⟨⟨n,b,hn,rfl⟩,⟨n',b',hn',rfl⟩,fun t z w hz hw => ?_⟩,
    ⟨⟨m,c,hm,rfl⟩,⟨m',c',hm',rfl⟩,fun t z w hz hw => ?_⟩⟩
  · have ht : 0 < Shells.Insertion.Split.dir true (t:ℝ) := NNReal.coe_pos.mpr hz.1
    have e : (Shells.Insertion.Split.dir true (t:ℝ)).toNNReal = t := Real.toNNReal_coe
    exact h t z w ((Shells.Insertion.Split.launch_side ht _ z).mpr (e.symm ▸ hz))
      ((Shells.Insertion.Split.launch_side ht _ w).mpr (e.symm ▸ hw))
  · have e' : Shells.Insertion.Split.dir false (-(t:ℝ)) = t := neg_neg _
    have ht : 0 < Shells.Insertion.Split.dir false (-(t:ℝ)) := e'.symm ▸ NNReal.coe_pos.mpr hz.1
    have e : (Shells.Insertion.Split.dir false (-(t:ℝ))).toNNReal = t := by
      rw [e',Real.toNNReal_coe]
    exact h (-t) z w ((Shells.Insertion.Split.launch_side ht _ z).mpr (e.symm ▸ hz))
      ((Shells.Insertion.Split.launch_side ht _ w).mpr (e.symm ▸ hw))

/-- **A fixed regular field** almost surely never rings together with a copy of the film. -/
lemma safe_fixed {Y : AxisZ} (hY : RegularAxis Y) {χ : S × S → AxisZ}
    (hr : ∀ᵐ w ∂X.law.prod X.law, RegularAxis (χ w))
    (hs : ∀ t, ∀ᵐ w ∂X.law.prod X.law, ∀ k, ¬ Launch (χ w) t k) :
    ∀ᵐ w ∂X.law.prod X.law, Safe Y (χ w) := by
  have hc := (ae_ball_iff (Exchange.Ops.launches_countable hY)).mpr fun t _ => hs t
  filter_upwards [hr,hc] with w h1 h2
  exact safe_of_launches hY h1 fun t k m hk => h2 t ⟨k,hk⟩ m

lemma film_axis_regular : ∀ᵐ w ∂X.law.prod X.law, RegularAxis (film X w) := by
  filter_upwards [Measure.ae_ae_of_ae_prod (safe_ae X.clocks)] with w hw
  obtain ⟨_,h⟩ := hw.exists
  exact h.left

/-- A field seen from another origin has no launch at a fixed time either. -/
lemma seen_still {χ : S × S → AxisZ} {s : ℝ} {y : ℤ}
    (h : ∀ᵐ w ∂X.law.prod X.law, SeenFrom s y (χ w) (film X w)) (t : ℝ) :
    ∀ᵐ w ∂X.law.prod X.law, ∀ k, ¬ Launch (χ w) t k := by
  filter_upwards [h,film_still X (t+s)] with w h1 h2 k hk
  exact h2 _ ((h1 t k.1 k.2).mpr hk)

open scoped Classical in
/-- **All origins.** The old field ψ is the film with its time moved by N, and the fresh field is
the film. The bound b is for all pairs of copies of the film and all boxes. Then outside an event of
probability at most b times the number of origins, at every origin (s, y) of O at most a fraction
η of the radii has the following defect: with probability above p over the fresh clocks, the field ψ
with its box refilled, seen from (s, y), fails Q. -/
theorem all_origins (Q : ℕ → AxisZ → Prop) (R : Finset ℕ) (O : Finset (ℝ × ℤ)) {p η b N : ℝ}
    {ψ : S × S → AxisZ} (hψ : ∀ᵐ w ∂X.law.prod X.law, SeenFrom (-N) 0 (ψ w) (film X w))
    (hψr : ∀ᵐ w ∂X.law.prod X.law, RegularAxis (ψ w))
    (lo hi : ℝ × ℤ → ℕ → ℝ) (F : ℝ × ℤ → ℕ → Set ℤ) (hab : ∀ i j, lo i j ≤ hi i j)
    (h : ∀ φ χ : S × S → AxisZ, FilmCopy X φ → FilmCopy X χ → ∀ (lo hi : ℕ → ℝ) (F : ℕ → Set ℤ),
      (X.law.prod X.law).real {ω | η * (R.card : ℝ) < ((R.filter fun j =>
        p < (X.law.prod X.law).real {ω' | ¬ Q j
          (fillBox (lo j) (hi j) (F j) (φ ω) (χ ω'))}).card : ℝ)} ≤ b) :
    (X.law.prod X.law).real {ω | ∃ i ∈ O, η * (R.card : ℝ) < ((R.filter fun j =>
      p < (X.law.prod X.law).real {ω' | ¬ ∃ Y₀, SeenFrom i.1 i.2 Y₀
        (fillBox (lo i j) (hi i j) (F i j) (ψ ω) (film X ω')) ∧ Q j Y₀}).card : ℝ)} ≤
      O.card * b := by
  set T := X.law.prod X.law
  have hO : {ω | ∃ i ∈ O, η * (R.card : ℝ) < ((R.filter fun j =>
      p < T.real {ω' | ¬ ∃ Y₀, SeenFrom i.1 i.2 Y₀
        (fillBox (lo i j) (hi i j) (F i j) (ψ ω) (film X ω')) ∧ Q j Y₀}).card : ℝ)} =
      ⋃ i ∈ O, {ω | η * (R.card : ℝ) < ((R.filter fun j =>
        p < T.real {ω' | ¬ ∃ Y₀, SeenFrom i.1 i.2 Y₀
          (fillBox (lo i j) (hi i j) (F i j) (ψ ω) (film X ω')) ∧ Q j Y₀}).card : ℝ)} := by
    ext ω
    simp only [mem_iUnion,mem_ofPred_eq,exists_prop]
  rw [hO]
  refine (measureReal_biUnion_finset_le O _).trans ((Finset.sum_le_card_nsmul O _ b
    fun i _ => ?_).trans_eq (nsmul_eq_mul _ _))
  obtain ⟨φ,hφ,hs,hsafe⟩ := seen_film X (i.1-N) i.2
  obtain ⟨χ,hχ,hs',hsafe'⟩ := seen_film X i.1 i.2
  have reg {φ : S × S → AxisZ} (h : ∀ᵐ q ∂T.prod T, Safe (φ q.1) (φ q.2)) :
      ∀ᵐ w ∂T, RegularAxis (φ w) := by
    filter_upwards [Measure.ae_ae_of_ae_prod h] with w hw
    obtain ⟨_,h⟩ := hw.exists
    exact h.left
  refine le_trans ?_ (h φ χ hφ hχ (fun j => lo i j - i.1) (fun j => hi i j - i.1)
    fun j => {k | k + i.2 ∈ F i j})
  have hl := ae_all_iff.mpr fun j => seen_still X hψ (lo i j)
  have hh := ae_all_iff.mpr fun j => seen_still X hψ (hi i j)
  have hl' := ae_all_iff.mpr fun j => film_still X (lo i j)
  have hh' := ae_all_iff.mpr fun j => film_still X (hi i j)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hs,hψ,hψr,reg hsafe,hl,hh] with ω k1 k1' r1 r2 k2 k3 hbad
  have k : SeenFrom i.1 i.2 (φ ω) (ψ ω) := by
    intro a z e
    have h := k1' (a+i.1) (z+i.2) e
    rw [add_zero,add_assoc,← sub_eq_add_neg] at h
    exact h.symm.trans (k1 a z e)
  refine lt_of_lt_of_le hbad (Nat.cast_le.mpr (Finset.card_le_card fun j hj => ?_))
  obtain ⟨hj,hjp⟩ := Finset.mem_filter.mp hj
  refine Finset.mem_filter.mpr ⟨hj,hjp.trans_le ?_⟩
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hs',hl',hh',safe_fixed X r2 (reg hsafe') (seen_still X hs'),
    safe_fixed X r1 (film_axis_regular X) (film_still X)] with ω' m1 m2 m3 m4 m5 hno hQ
  exact hno ⟨_,Exchange.Cuts.fill_seen (hab i j) m5 m4 k m1 (k2 j) (k3 j) (m2 j) (m3 j),hQ⟩

end TetrominoDeposition.Mix
