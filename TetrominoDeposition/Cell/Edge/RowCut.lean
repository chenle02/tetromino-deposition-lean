/-
Le Chen. The edge chord, module 10: cutting a film to a set of rows. Keep the clock rows and
the flags of the sites in S and clear the others. The cut film is ready when the film is ready
(it has fewer rings), it is a function of the rows in S only, and cuts to disjoint sets of
rows are independent under the film law (the rows are independent, the flags are independent,
and the clocks are independent of the flags). With the locality of profiles this gives the
truncated scores of the separated covariance (Book, Chapter 14).
-/
module

public import TetrominoDeposition.Cell.Edge.Locality

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell.Edge

open Graphical Chord

/-! ### Independence of disjoint rows -/

section Indep

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

/-- The coordinates of a film: the clock rows (left) and the flags (right). -/
abbrev Coord := ℤ ⊕ (ℤ × ℕ)

/-- The sigma algebra of one coordinate. -/
abbrev coordSig : Coord → MeasurableSpace Film
  | .inl z => MeasurableSpace.comap (fun f => frames f z) inferInstance
  | .inr p => MeasurableSpace.comap (fun f => flags f p) inferInstance

/-- The coordinates of the rows in S. -/
def rowIdx (S : Set ℤ) : Set Coord := {i | Sum.elim (· ∈ S) (fun p => p.1 ∈ S) i}

/-- The sigma algebra of the rows in S. -/
abbrev rowSig (S : Set ℤ) : MeasurableSpace Film := ⨆ i ∈ rowIdx S, coordSig i

lemma frames_row_meas (z : ℤ) : Measurable fun f : Film => frames f z :=
  (measurable_pi_apply z).comp frames_meas

lemma flags_row_meas (p : ℤ × ℕ) : Measurable fun f : Film => flags f p :=
  (measurable_pi_apply p).comp flags_meas

lemma coordSig_le (i : Coord) : coordSig i ≤ (inferInstance : MeasurableSpace Film) := by
  cases i with
  | inl z => exact (frames_row_meas z).comap_le
  | inr p => exact (flags_row_meas p).comap_le

lemma coordSig_le_row {S : Set ℤ} {i : Coord} (hi : i ∈ rowIdx S) : coordSig i ≤ rowSig S :=
  le_iSup₂ (f := fun i (_ : i ∈ rowIdx S) => coordSig i) i hi

lemma row_comap_frames (z : ℤ) :
    MeasurableSpace.comap (fun f : Film => frames f z) inferInstance ≤
      MeasurableSpace.comap frames inferInstance := by
  rw [show (fun f : Film => frames f z) = (fun n : Counts => n z) ∘ frames from rfl,
    ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply z).comap_le

lemma row_comap_flags (p : ℤ × ℕ) :
    MeasurableSpace.comap (fun f : Film => flags f p) inferInstance ≤
      MeasurableSpace.comap flags inferInstance := by
  rw [show (fun f : Film => flags f p) = (fun b : Bits => b p) ∘ flags from rfl,
    ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply p).comap_le

omit [IsProbabilityMeasure ρ] in
/-- All the coordinates of the film are independent. -/
lemma coord_indep (hcρ : MarkedClocks α ρ frames flags) : iIndep coordSig ρ := by
  have hN : iIndep (fun z => MeasurableSpace.comap (fun f : Film => frames f z) inferInstance)
      ρ := (iIndepFun_iff_iIndep _ _ _).1 hcρ.1.2.2.1
  have hB : iIndep (fun p => MeasurableSpace.comap (fun f : Film => flags f p) inferInstance)
      ρ := (iIndepFun_iff_iIndep _ _ _).1 hcρ.2.2.2.1
  have hNB := (IndepFun_iff_Indep _ _ _).1 hcρ.2.2.1
  rw [iIndep_iff]
  intro s g hg
  have e : (⋂ i ∈ s, g i) = (⋂ z ∈ s.toLeft, g (.inl z)) ∩ ⋂ p ∈ s.toRight, g (.inr p) := by
    ext f
    simp only [Set.mem_iInter, Set.mem_inter_iff, Finset.mem_toLeft, Finset.mem_toRight]
    exact Sum.forall
  have hL : MeasurableSet[MeasurableSpace.comap frames inferInstance]
      (⋂ z ∈ s.toLeft, g (.inl z)) :=
    Finset.measurableSet_biInter (m := MeasurableSpace.comap frames inferInstance) _
      fun z hz => row_comap_frames z _ (hg (.inl z) (Finset.mem_toLeft.1 hz))
  have hR : MeasurableSet[MeasurableSpace.comap flags inferInstance]
      (⋂ p ∈ s.toRight, g (.inr p)) :=
    Finset.measurableSet_biInter (m := MeasurableSpace.comap flags inferInstance) _
      fun p hp => row_comap_flags p _ (hg (.inr p) (Finset.mem_toRight.1 hp))
  rw [e, (Indep_iff _ _ _).1 hNB _ _ hL hR,
    hN.meas_biInter (s := fun z => g (.inl z)) fun z hz => hg _ (Finset.mem_toLeft.1 hz),
    hB.meas_biInter (s := fun p => g (.inr p)) fun p hp => hg _ (Finset.mem_toRight.1 hp),
    Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]

lemma rowIdx_disjoint {S S' : Set ℤ} (h : Disjoint S S') : Disjoint (rowIdx S) (rowIdx S') := by
  refine Set.disjoint_left.2 fun i hi hi' => ?_
  cases i with
  | inl z => exact Set.disjoint_left.1 h hi hi'
  | inr p => exact Set.disjoint_left.1 h hi hi'

omit [IsProbabilityMeasure ρ] in
/-- The rows in disjoint sets are independent. -/
theorem rows_indep (hcρ : MarkedClocks α ρ frames flags) {S S' : Set ℤ} (h : Disjoint S S') :
    Indep (rowSig S) (rowSig S') ρ :=
  indep_iSup_of_disjoint coordSig_le (coord_indep hcρ) (rowIdx_disjoint h)

end Indep

/-! ### The cut film -/

section Cut

open Classical in
/-- Keep the rows in S (clocks and flags); clear the others (no rings, flag false). -/
def cutCat (S : Set ℤ) (f : Film) : Catalogue :=
  (fun z => if z ∈ S then frames f z else 0,
    fun p => cell (if p.1 ∈ S then flags f p else false))

lemma cutCat_mem (S : Set ℤ) (f : Film) : cutCat S f ∈ filmSpace := by
  classical
  refine ⟨fun i => ?_, fun p => rfl⟩
  by_cases h : i ∈ S
  · simp only [cutCat, h, ↓reduceIte]; exact f.property.1 i
  · simp only [cutCat, h, ↓reduceIte]
    exact ⟨rfl, monotone_const, IsCadlag.const⟩

/-- The film cut to the rows in S. -/
def cutRows (S : Set ℤ) (f : Film) : Film := ⟨cutCat S f, cutCat_mem S f⟩

open Classical in
lemma cut_frames (S : Set ℤ) (f : Film) (z : ℤ) :
    frames (cutRows S f) z = if z ∈ S then frames f z else 0 := rfl

lemma cut_frames_in {S : Set ℤ} (f : Film) {z : ℤ} (h : z ∈ S) :
    frames (cutRows S f) z = frames f z := by
  classical
  simp only [cut_frames, h, ↓reduceIte]

lemma cut_frames_out {S : Set ℤ} (f : Film) {z : ℤ} (h : z ∉ S) :
    frames (cutRows S f) z = 0 := by
  classical
  simp only [cut_frames, h, ↓reduceIte]

lemma cut_cell_in {S : Set ℤ} (f : Film) {z : ℤ} (h : z ∈ S) (i : ℕ) :
    (cutRows S f).val.2 (z, i) = f.val.2 (z, i) := by
  classical
  change cell (if z ∈ S then flags f (z, i) else false) = f.val.2 (z, i)
  simp only [h, ↓reduceIte]
  rw [f.property.2 (z, i)]
  rfl

/-- Measurability into a product for a sigma algebra that is not the instance. -/
lemma meas_pi_of {A ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {m : MeasurableSpace A} {g : A → ∀ i, X i} (h : ∀ i, Measurable[m] fun x => g x i) :
    Measurable[m] g := by
  simp_rw [measurable_iff_comap_le, MeasurableSpace.pi, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp, Function.comp_def, iSup_le_iff]
  exact fun i => measurable_iff_comap_le.1 (h i)

/-- The cut film is a function of the rows in S only. -/
lemma cutRows_meas (S : Set ℤ) : Measurable[rowSig S] (cutRows S) := by
  classical
  refine Measurable.subtype_mk (Measurable.prodMk ?_ ?_)
  · refine meas_pi_of fun z => ?_
    by_cases h : z ∈ S
    · simp only [h, ↓reduceIte]
      exact (comap_measurable _).mono (coordSig_le_row (i := .inl z) h) le_rfl
    · simp only [h, ↓reduceIte]
      exact measurable_const
  · refine meas_pi_of fun p => (measurable_of_countable cell).comp ?_
    by_cases h : p.1 ∈ S
    · simp only [h, ↓reduceIte]
      exact (comap_measurable _).mono (coordSig_le_row (i := .inr p) h) le_rfl
    · simp only [h, ↓reduceIte]
      exact measurable_const

/-- Functions of cuts to disjoint sets of rows are independent. -/
theorem cut_indep {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]
    (hcρ : MarkedClocks α ρ frames flags) {S S' : Set ℤ} (h : Disjoint S S')
    {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ] {F : Film → β} {G : Film → γ}
    (hF : Measurable F) (hG : Measurable G) :
    IndepFun (fun f => F (cutRows S f)) (fun f => G (cutRows S' f)) ρ := by
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_right
    (indep_of_indep_of_le_left (rows_indep hcρ h) (hF.comp (cutRows_meas S)).comap_le)
    (hG.comp (cutRows_meas S')).comap_le

end Cut

/-! ### The cut film is ready -/

section Ready

variable {n n' : Counts}

lemma series_mono (h : ∀ z u, ring n z u → ring n' z u) {s : Time} {J C : Finset ℤ} :
    ∀ {k : ℕ} {x : ℤ} {w : Set Time}, series n s J C k x w → series n' s J C k x w
  | 0, _, _, _ => trivial
  | _ + 1, _, _, ⟨u, hu, j, hj, hr, c, hc, tail⟩ =>
    ⟨u, hu, j, hj, h _ _ hr, c, hc, series_mono h tail⟩

lemma ahead_mono (h : ∀ z u, ring n z u → ring n' z u) {t : Time} {J C : Finset ℤ} :
    ∀ {k : ℕ} {x : ℤ} {s : Time}, ahead n t J C k x s → ahead n' t J C k x s
  | 0, _, _, _ => trivial
  | _ + 1, _, _, ⟨u, hu, c, hc, hr, j, hj, tail⟩ =>
    ⟨u, hu, c, hc, h _ _ hr, j, hj, ahead_mono h tail⟩

lemma chain_mono (h : ∀ z u, ring n z u → ring n' z u) {s : Time} :
    ∀ {k : ℕ} {x : ℤ} {w : Set Time}, chain n s k x w → chain n' s k x w
  | 0, _, _, _ => trivial
  | _ + 1, _, _, ⟨u, hu, j, hj, hr, c, hc, tail⟩ =>
    ⟨u, hu, j, hj, h _ _ hr, c, hc, chain_mono h tail⟩

lemma seek_mono (h : ∀ z u, ring n z u → ring n' z u) {side : EndFixed} {J C : Finset ℤ}
    {s t : Time} {z : ℤ} {k : ℕ} : seek side n J C s t z k → seek side n' J C s t z k := by
  cases side with
  | output => exact series_mono h
  | input => exact ahead_mono h

lemma search_of_exact (hn : exactDepth n) (side : EndFixed) (J C : Finset ℤ) :
    boundedSearch n side J C := by
  intro s t hst z
  refine ⟨extent (seek side n J C s t z), fun hk => ?_⟩
  have := (hn side J C s t hst z _).1 hk
  omega

lemma exact_of_rings (h : ∀ z u, ring n' z u → ring n z u) (hn : exactDepth n) :
    exactDepth n' :=
  exactDepth_of_finite fun side J C s t hst z => by
    obtain ⟨k, hk⟩ := search_of_exact hn side J C s t hst z
    exact ⟨k, fun h' => hk (seek_mono h h')⟩

lemma leftLim_zero (t : Time) : Function.leftLim (0 : Time → ℕ) t = 0 :=
  Nat.le_zero.1 ((monotone_const (β := ℕ) (c := 0)).leftLim_le le_rfl)

variable {S : Set ℤ} {f : Film}

lemma ring_cut {z : ℤ} {u : Time} (h : ring (frames (cutRows S f)) z u) : ring (frames f) z u := by
  by_cases hz : z ∈ S
  · rwa [ring, cut_frames_in f hz] at h
  · rw [ring, cut_frames_out f hz] at h
    exact absurd h.2 (by simp)

lemma ring_cut_mem {z : ℤ} {u : Time} (h : ring (frames (cutRows S f)) z u) : z ∈ S := by
  by_contra hz
  rw [ring, cut_frames_out f hz] at h
  exact absurd h.2 (by simp)

lemma regular_cut (hf : regular (frames f)) : regular (frames (cutRows S f)) := by
  intro a
  obtain ⟨h0, hm, hc⟩ := (cutRows S f).property.1 a
  refine ⟨h0, hm, hc, fun T => (hf a).2.2.2.1 T |>.subset fun t ht => ⟨ht.1, ring_cut ht.2⟩,
    fun t ht => ?_⟩
  have ha := ring_cut_mem ht
  obtain ⟨e1, e2⟩ := (hf a).2.2.2.2 t (ring_cut ht)
  refine ⟨by rw [cut_frames_in f ha]; exact e1, fun a' ha' => ?_⟩
  by_cases h : a' ∈ S
  · rw [cut_frames_in f h]; exact e2 a' ha'
  · rw [cut_frames_out f h, leftLim_zero]; rfl

/-- The cut of a ready film is ready. -/
lemma ready_cut (hf : readyFilm f) : readyFilm (cutRows S f) :=
  ⟨⟨regular_cut hf.1.1, fun s t hst x => by
      obtain ⟨k, hk⟩ := hf.1.2 s t hst x
      exact ⟨k, fun h => hk (chain_mono (fun _ _ => ring_cut) h)⟩⟩,
    exact_of_rings (fun _ _ => ring_cut) hf.2⟩

end Ready

/-! ### Truncated profiles -/

section Trunc

/-- The rows within 4k + 4 of a. -/
def ballRows (a : ℤ) (k : ℕ) : Set ℤ := {z | |z - a| ≤ 4 * k + 4}

/-- The truncated profile: the profile of the film cut to the rows within 4k + 4 of a. -/
def tprof (r : Time) (a : ℤ) (k : ℕ) (f : Film) : ℝ := prof r a (cutRows (ballRows a k) f)

lemma rowSig_le (S : Set ℤ) : rowSig S ≤ (inferInstance : MeasurableSpace Film) :=
  iSup₂_le fun i _ => coordSig_le i

lemma cutRows_meas' (S : Set ℤ) : Measurable (cutRows S) :=
  (cutRows_meas S).mono (rowSig_le S) le_rfl

lemma tprof_meas (r : Time) (a : ℤ) (k : ℕ) : Measurable (tprof r a k) :=
  (prof_meas r a).comp (cutRows_meas' (ballRows a k))

/-- On a ready film with no chain of k + 1 steps from a during (0, r], the profile is the
truncated profile. -/
lemma prof_eq_tprof {f : Film} {r : Time} {a : ℤ} {k : ℕ} (hf : readyFilm f)
    (hd : ¬ chain (frames f) 0 (k + 1) a (Set.Ioc 0 r)) : prof r a f = tprof r a k f :=
  prof_local hf (ready_cut hf)
    (fun _ hz => ⟨(cut_frames_in (S := ballRows a k) f hz).symm,
      fun i => (cut_cell_in (S := ballRows a k) f hz i).symm⟩) hd

/-- Truncated profiles at sites whose balls are disjoint are independent. -/
theorem tprof_indep {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]
    (hcρ : MarkedClocks α ρ frames flags) {r : Time} {a b : ℤ} {k : ℕ}
    (h : Disjoint (ballRows a k) (ballRows b k)) {φ ψ : ℝ → ℝ} (hφ : Measurable φ)
    (hψ : Measurable ψ) :
    IndepFun (fun f => φ (tprof r a k f)) (fun f => ψ (tprof r b k f)) ρ :=
  cut_indep hcρ h (hφ.comp (prof_meas r a)) (hψ.comp (prof_meas r b))

end Trunc

end TetrominoDeposition.Cell.Edge
