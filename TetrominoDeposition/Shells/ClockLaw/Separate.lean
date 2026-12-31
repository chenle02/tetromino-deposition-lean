/-
Le Chen. Functions of separate regions are independent. Book, Chapter 16. First clause of
`Diameter.ClockLaw`.
-/
module

public import TetrominoDeposition.Shells.ClockLaw.Window
public import TetrominoDeposition.Cell.DisjointRegions
public import TetrominoDeposition.Cell.HalfSwapLaw

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace TetrominoDeposition.Shells.Fresh

open Cell (AxisZ RecordZ Tag Horizon Observation)
open Graphical (Counts regular ring)
open Diameter (Region)

universe u

/-- Independent families on two spaces are independent in pairs. -/
lemma pair_independent {ι β γ Ω Ω' : Type*} [Fintype ι] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {U : ι → Ω → β} {V : ι → Ω' → γ}
    (hU : ∀ i, Measurable (U i)) (hV : ∀ i, Measurable (V i))
    (iU : iIndepFun U P) (iV : iIndepFun V P') :
    iIndepFun (fun i (z : Ω × Ω') => (U i z.1, V i z.2)) (P.prod P') := by
  have mU : Measurable fun ω i => U i ω := Measurable.of_eval hU
  have mV : Measurable fun ω i => V i ω := Measurable.of_eval hV
  have pU (i : ι) : IsProbabilityMeasure (P.map (U i)) :=
    (Measure.isProbabilityMeasure_map_iff (hU i).aemeasurable).mpr inferInstance
  have pV (i : ι) : IsProbabilityMeasure (P'.map (V i)) :=
    (Measure.isProbabilityMeasure_map_iff (hV i).aemeasurable).mpr inferInstance
  have mW : Measurable fun (z : Ω × Ω') i => (U i z.1, V i z.2) := by fun_prop
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i => by fun_prop]
  let e := MeasurableEquiv.arrowProdEquivProdArrow β γ ι
  apply e.map_measurableEquiv_injective
  have h1 : (fun i => (P.prod P').map fun z => (U i z.1, V i z.2)) =
      fun i => (P.map (U i)).prod (P'.map (V i)) :=
    funext fun i => (Measure.map_prod_map P P' (hU i) (hV i)).symm
  rw [h1, (measurePreserving_arrowProdEquivProdArrow β γ ι _ _).map_eq,
    Measure.map_map e.measurable mW, ← iU.map_fun_eq_pi_map fun i => (hU i).aemeasurable,
    ← iV.map_fun_eq_pi_map fun i => (hV i).aemeasurable, Measure.map_prod_map P P' mU mV]
  rfl

lemma jump_ring {n : Counts} (hn : regular n) {b : Cell.Bits} {p : Tag} {t : ℝ≥0}
    (hj : Jump (Cell.storeField (Cell.fieldOf n b)) p t) : ring n p.1 t := by
  have h1 := (Half.ring ⟨n, b, hn, rfl⟩ p t).mpr hj
  have h2 : ring (Cell.stream p.2 n b) p.1 t := by
    simpa [Cell.storeField, Cell.fieldOf] using h1
  exact ((Cell.stream_ring hn b p.2).mp h2).1

lemma launch_jump {X : AxisZ} (hX : RegularAxis X) (t : ℝ) (z : Tag) :
    Launch X t z ↔ if 0 < t then Jump X.1 z t.toNNReal else Jump X.2 z (-t).toNNReal := by
  obtain ⟨h1, h2⟩ := regular_iff.mp hX
  unfold Launch
  split_ifs with h
  · simpa [h, abs_of_pos h] using h1.ring z t.toNNReal
  · simpa [h, abs_of_nonpos (not_lt.mp h)] using h2.ring z (-t).toNNReal

open scoped Classical in
/-- The window (s,t] at the sites of D and nothing elsewhere. -/
def face (D : Region) (r : ℝ) : Horizon := fun p => if p.1 ∈ D.sites then r.toNNReal else 0

lemma face_le (D : Region) {r s : ℝ} (h : r ≤ s) (p : Tag) : face D r p ≤ face D s p := by
  unfold face
  split_ifs
  · exact Real.toNNReal_le_toNNReal h
  · exact le_rfl

/-- The launches of one half in its windows, read from the interval counts there. -/
def read (A B : Horizon) (r : Observation → ℕ) : RecordZ :=
  fun p t => (r (p, min t (A p), min t (B p)) : ℤ)

lemma read_meas (A B : Horizon) : Measurable (read A B) := by
  unfold read
  fun_prop

def window (A B : Horizon) : Tag → Set ℝ≥0 := fun p => Ioc (A p) (B p)

lemma read_region {A B : Horizon} (h : ∀ p, A p ≤ B p) {n : Counts} (hn : regular n)
    (b : Cell.Bits) : read A B (Cell.region (window A B) (Cell.fieldOf n b)) =
      thin A B (Cell.storeField (Cell.fieldOf n b)) := by
  funext p t
  have hm : Monotone (Cell.fieldOf n b p) := ((regular_stream hn b p.2) p.1).2.1
  have hle : min t (A p) ≤ min t (B p) := min_le_min_left t (h p)
  have hs : Ioc (min t (A p)) (min t (B p)) ⊆ window A B p := by
    rintro s ⟨h1, h2⟩
    refine ⟨?_, h2.trans (min_le_right _ _)⟩
    rcases min_lt_iff.mp h1 with h3 | h3
    · exact absurd (h2.trans (min_le_left _ _)) (not_le.mpr h3)
    · exact h3
  rw [thin_apply h, read, Cell.region]
  simp only [hle, hs, and_self, ite_true]
  exact Nat.cast_sub (hm hle)

/-- Keep only the launches of an axis in the region D. -/
def restrict (D : Region) (X : AxisZ) : AxisZ :=
  (thin (face D D.lo) (face D D.hi) X.1, thin (face D (-D.hi)) (face D (-D.lo)) X.2)

lemma restrict_local {R : Type} {D : Region} (hD : D.lo < D.hi) {g : AxisZ → R} (hg : D.Local g)
    {X : AxisZ} (hX : RegularAxis X) (h1 : ∀ p, ¬ Jump X.1 p D.lo.toNNReal)
    (h2 : ∀ p, ¬ Jump X.2 p (-D.hi).toNNReal) : g (restrict D X) = g X := by
  obtain ⟨x1, x2⟩ := regular_iff.mp hX
  have l1 := face_le D hD.le
  have l2 := face_le D (neg_le_neg hD.le)
  have s1 := simple_of_half x1
  have s2 := simple_of_half x2
  have hR : RegularAxis (restrict D X) :=
    regular_iff.mpr ⟨(thin_simple l1 s1).half, (thin_simple l2 s2).half⟩
  refine hg _ _ hR hX fun t ht z hz => ?_
  rw [launch_jump hR, launch_jump hX]
  split_ifs with h0
  · rw [restrict, thin_jump l1 s1]
    refine and_iff_right_of_imp fun hj => ?_
    simp only [face, hz, ite_true]
    exact ⟨lt_of_le_of_ne (Real.toNNReal_le_toNNReal ht.1) fun he => h1 z (he ▸ hj),
      Real.toNNReal_le_toNNReal ht.2⟩
  · rw [restrict, thin_jump l2 s2]
    refine and_iff_right_of_imp fun hj => ?_
    simp only [face, hz, ite_true]
    exact ⟨lt_of_le_of_ne (Real.toNNReal_le_toNNReal (neg_le_neg ht.2)) fun he => h2 z (he ▸ hj),
      Real.toNNReal_le_toNNReal (neg_le_neg ht.1)⟩

lemma window_disjoint {D E : Region} {a b c d : ℝ} (h : b ≤ c ∨ d ≤ a ∨ Disjoint D.sites E.sites)
    (p : Tag) : Disjoint (window (face D a) (face D b) p) (window (face E c) (face E d) p) := by
  rw [Set.disjoint_left]
  rintro t ⟨h1, h2⟩ ⟨h3, h4⟩
  unfold face at h1 h2 h3 h4
  split_ifs at h1 h2 h3 h4 with hD hE
  · rcases h with h | h | h
    · exact absurd (h3.trans_le (h2.trans (Real.toNNReal_le_toNNReal h))) (lt_irrefl _)
    · exact absurd (h1.trans_le (h4.trans (Real.toNNReal_le_toNNReal h))) (lt_irrefl _)
    · exact Set.disjoint_left.mp h hD hE
  all_goals first
    | exact absurd (h3.trans_le h4) (lt_irrefl _)
    | exact absurd (h1.trans_le h2) (lt_irrefl _)

variable {α : unitInterval} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Cell.Bits}

lemma no_jump (h : MarkedClocks α P N B) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ p, ¬ Jump (Cell.stored N B ω) p t := by
  filter_upwards [Graphical.regular_ae h.1,
    (Cell.independentStreams.2 α Ω P N B h).2.2.2.2.2 t] with ω hn hr p hj
  exact (hr p.1).1 (jump_ring hn hj)

theorem separate (h : MarkedClocks α P N B) (ι : Type) [Fintype ι] (D : ι → Region)
    (hD : ∀ i, (D i).lo < (D i).hi) (hd : ∀ i j, i ≠ j → (D i).apart (D j))
    (g : ι → AxisZ → ℝ) (mg : ∀ i, Measurable (g i)) (hg : ∀ i, (D i).Local (g i)) :
    iIndepFun g ((P.prod P).map (Prod.map (Cell.stored N B) (Cell.stored N B))) := by
  have ms := Cell.stored_meas h
  have mF := ms.prodMap ms
  have : IsProbabilityMeasure ((P.prod P).map (Prod.map (Cell.stored N B) (Cell.stored N B))) :=
    (Measure.isProbabilityMeasure_map_iff mF.aemeasurable).mpr inferInstance
  let U : ι → Ω → Observation → ℕ := fun i =>
    Cell.region (window (face (D i) (D i).lo) (face (D i) (D i).hi)) ∘ Cell.clocksOf N B
  let V : ι → Ω → Observation → ℕ := fun i =>
    Cell.region (window (face (D i) (-(D i).hi)) (face (D i) (-(D i).lo))) ∘ Cell.clocksOf N B
  have mU (i : ι) : Measurable (U i) := (Cell.region_meas _).comp (Cell.clocks_meas h)
  have mV (i : ι) : Measurable (V i) := (Cell.region_meas _).comp (Cell.clocks_meas h)
  have iU : iIndepFun U P := Cell.regions_independent h fun p i j hij => window_disjoint (hd i j hij) p
  have iV : iIndepFun V P := Cell.regions_independent h fun p i j hij => window_disjoint (by
    rcases hd i j hij with h | h | h
    · exact .inr (.inl (neg_le_neg h))
    · exact .inl (neg_le_neg h)
    · exact .inr (.inr h)) p
  let G : ι → (Observation → ℕ) × (Observation → ℕ) → ℝ := fun i r =>
    g i (read (face (D i) (D i).lo) (face (D i) (D i).hi) r.1,
      read (face (D i) (-(D i).hi)) (face (D i) (-(D i).lo)) r.2)
  have mG (i : ι) : Measurable (G i) := (mg i).comp
    (((read_meas _ _).comp measurable_fst).prodMk ((read_meas _ _).comp measurable_snd))
  have key : iIndepFun (fun i => g i ∘ Prod.map (Cell.stored N B) (Cell.stored N B))
      (P.prod P) := by
    refine ((pair_independent mU mV iU iV).comp G mG).congr fun i => ?_
    have q1 := Measure.quasiMeasurePreserving_fst (μ := P) (ν := P)
    have q2 := Measure.quasiMeasurePreserving_snd (μ := P) (ν := P)
    filter_upwards [q1.ae (Graphical.regular_ae h.1), q2.ae (Graphical.regular_ae h.1),
      q1.ae (no_jump h (D i).lo.toNNReal), q2.ae (no_jump h (-(D i).hi).toNNReal)] with z r1 r2 f1 f2
    have hX : RegularAxis (Prod.map (Cell.stored N B) (Cell.stored N B) z) :=
      regular_iff.mpr ⟨⟨_, _, r1, rfl⟩, ⟨_, _, r2, rfl⟩⟩
    refine Eq.trans (congrArg (g i) (Prod.ext ?_ ?_)) (restrict_local (hD i) (hg i) hX f1 f2)
    · exact read_region (face_le (D i) (hD i).le) r1 _
    · exact read_region (face_le (D i) (neg_le_neg (hD i).le)) r2 _
  have mgF (i : ι) := (mg i).comp mF
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (mg i).aemeasurable,
    Measure.map_map (Measurable.of_eval mg) mF]
  refine (key.map_fun_eq_pi_map fun i => (mgF i).aemeasurable).trans ?_
  congr 1
  funext i
  exact (Measure.map_map (mg i) mF).symm

end TetrominoDeposition.Shells.Fresh
