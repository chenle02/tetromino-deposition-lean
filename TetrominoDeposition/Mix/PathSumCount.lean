/-
Le Chen. Proof of `PathSum`, step 1: a noise path has the same steps as a path of the library
on which every ring is sticky. The library's path count then gives the first two clauses.
-/
module

public import TetrominoDeposition.Mix.PathSumTarget
public import TetrominoDeposition.Cell.CountPathClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal ENNReal

namespace TetrominoDeposition.Mix

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {n : Counts} {w : Noise} {r : ℝ} {a t : Time} {e : Bool} {y : ℤ}
  {l : List ℤ}

/-- Every ring is sticky. -/
lemma plain_clocks (h : RateOne P N) : MarkedClocks 1 P N (fun _ => allSticky) := by
  refine ⟨h,measurable_const,indepFun_const_right _ _,?_,fun j => ?_⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S A _
    by_cases hA : ∀ i ∈ S, true ∈ A i
    · rw [Finset.prod_congr rfl fun i hi => show P ((fun _ => allSticky i) ⁻¹' A i) = 1 by
        rw [show (fun _ : Ω => allSticky i) ⁻¹' A i = univ from
          preimage_const_of_mem (hA i hi), measure_univ], Finset.prod_const_one]
      rw [show (⋂ i ∈ S, (fun _ : Ω => allSticky i) ⁻¹' A i) = univ from
        eq_univ_of_forall fun ω => mem_iInter₂.mpr hA, measure_univ]
    · push Not at hA
      obtain ⟨i,hi,hA⟩ := hA
      have hz : (fun _ : Ω => allSticky i) ⁻¹' A i = ∅ := preimage_const_of_notMem hA
      rw [Finset.prod_eq_zero hi (by rw [hz, measure_empty])]
      exact measure_mono_null (biInter_subset_of_mem hi) (by rw [hz, measure_empty])
  · rw [bernoulliMeasure_one]
    exact hasLaw_dirac_iff.mpr (ae_of_all _ fun _ => rfl)

lemma plain_stream (n : Counts) : stream true n allSticky = n := by
  funext i t
  simp [stream_repr, tally, Cell.pick, splitCount, hits, allSticky]

lemma window_false (a t : Time) : window false a t = Ioo a t := by simp [window]
lemma window_true (a t : Time) : window true a t = Ioc a t := by simp [window]

/-- The words of the noise paths are the words of the sticky paths. -/
lemma route_words (r : ℝ) (n : Counts) (w : Noise) (a : Time) (l : List ℤ) (e : Bool)
    (t : Time) (y : ℤ) :
    (∃ x q, Route n (marks allSticky) a y (window e a t) l x q) ↔
      ∃ x q, NoiseRoute r n w a e t y l x q := by
  induction l generalizing e t y with
  | nil =>
    constructor
    · rintro ⟨x,q,h⟩
      cases h with
      | stop no => exact ⟨_,_,.stop fun v hv hr => no v hv (cover_iff.mpr hr)⟩
    · rintro ⟨x,q,h⟩
      cases h with
      | stop no => exact ⟨_,_,.stop fun v hv hc => no v hv (cover_iff.mp hc)⟩
  | cons c l ih =>
    constructor
    · rintro ⟨x,q,h⟩
      cases h with
      | @step _ _ u b g _ _ _ _ hu fire hit last read tail =>
        obtain ⟨hj,hc⟩ := fits_launch (cell_fit allSticky) fire hit read
        rw [Finset.mem_singleton] at hj
        obtain rfl : y = b := sub_eq_zero.mp hj
        rw [← window_false] at tail
        obtain ⟨x',q',tail⟩ := (ih false u (y+c)).mp ⟨_,_,tail⟩
        exact ⟨_,_,.step hu fire.1 (fun v hv hr => last v hv (cover_iff.mpr hr))
          (by simpa [letters] using hc) tail⟩
    · rintro ⟨x,q,h⟩
      cases h with
      | @step _ _ _ u _ _ _ q' hu hit last hc tail =>
        obtain ⟨x',q',tail⟩ := (ih false u (y+c)).mpr ⟨_,_,tail⟩
        rw [window_false] at tail
        refine ⟨x',_,.step (g := cell true) hu ⟨hit,rfl⟩ ?_
          (fun v hv hv' => last v hv (cover_iff.mp hv')) ?_ tail⟩
        · rw [(cell_data _).1, sub_self]; exact Finset.mem_singleton_self 0
        · rw [(cell_data _).2.1]; simpa using hc

/-- The steps determine the start and the reward. -/
lemma route_unique {cs : List ℤ} {x x' : ℤ} {q q' : ℝ} (h : NoiseRoute r n w a e t y cs x q)
    (h' : NoiseRoute r n w a e t y cs x' q') : x = x' ∧ q = q' := by
  induction h generalizing x' q' with
  | stop _ => cases h' with
    | stop _ => exact ⟨rfl,rfl⟩
  | step hu hit last _ _ ih => cases h' with
    | step hu' hit' last' _ tail' =>
      obtain rfl := le_antisymm (last' _ hu hit) (last _ hu' hit')
      obtain ⟨rfl,rfl⟩ := ih tail'
      exact ⟨rfl,rfl⟩

lemma routes_fst_inj : InjOn Prod.fst (noiseRoutes r n w a t y) := by
  rintro ⟨l,x,q⟩ h ⟨l',x',q'⟩ h' (rfl : l = l')
  obtain ⟨rfl,rfl⟩ := route_unique h h'
  rfl

lemma sticky_fst_inj : InjOn Prod.fst (stickyPaths n allSticky a t y) := by
  rintro ⟨l,x,q⟩ h ⟨l',x',q'⟩ h' (rfl : l = l')
  have h1 := route_value h
  have h2 := route_value h'
  exact h1.trans h2.symm

lemma same_words (r : ℝ) (n : Counts) (w : Noise) (a t : Time) (y : ℤ) :
    Prod.fst '' noiseRoutes r n w a t y = Prod.fst '' stickyPaths n allSticky a t y := by
  ext l
  have h := route_words r n w a l true t y
  rw [window_true] at h
  unfold stickyPaths
  rw [plain_stream]
  constructor
  · rintro ⟨⟨_,x,q⟩,hp,rfl⟩
    obtain ⟨x,q,hp⟩ := h.mpr ⟨_,_,hp⟩
    exact ⟨(_,x,q),hp,rfl⟩
  · rintro ⟨⟨_,x,q⟩,hp,rfl⟩
    obtain ⟨x,q,hp⟩ := h.mp ⟨_,_,hp⟩
    exact ⟨(_,x,q),hp,rfl⟩

lemma same_count (r : ℝ) (n : Counts) (w : Noise) (a t : Time) (y : ℤ) (k : ℕ) :
    {p ∈ noiseRoutes r n w a t y | p.1.length = k}.ncard = stickyCount n allSticky a t y k := by
  have key {X : Type} (A : Set (List ℤ × X)) :
      Prod.fst '' {p ∈ A | p.1.length = k} = {l ∈ Prod.fst '' A | l.length = k} := by
    ext l
    constructor
    · rintro ⟨p,⟨hp,hk⟩,rfl⟩
      exact ⟨⟨p,hp,rfl⟩,hk⟩
    · rintro ⟨⟨p,hp,rfl⟩,hk⟩
      exact ⟨p,⟨hp,hk⟩,rfl⟩
  unfold stickyCount
  rw [← (routes_fst_inj.mono (sep_subset _ _)).ncard_image,
    ← (sticky_fst_inj.mono (sep_subset _ _)).ncard_image, key, key, same_words]

/-- The first two clauses of `PathSum`. -/
lemma path_count (h : RateOne P N) (W : Ω → Noise) (r : ℝ) (hat : a ≤ t) (y : ℤ) :
    let T := (t : ℝ) - a
    let R := fun ω => noiseRoutes r (N ω) (W ω) a t y
    (∀ᵐ ω ∂P, (R ω).Finite) ∧
    ∀ k : ℕ,
      let C := fun ω => ({p ∈ R ω | p.1.length = k}.ncard : ℝ)
      Integrable C P ∧ (∫ ω, C ω ∂P) = Real.exp (-T) * (3 * T) ^ k / k.factorial ∧
      P.real {ω | ∃ p ∈ R ω, k ≤ p.1.length} ≤ (3 * T) ^ k / k.factorial := by
  intro T R
  obtain ⟨hf,hk,-⟩ := pathCounts 1 (by norm_num) Ω P N (fun _ => allSticky) (plain_clocks h)
    a t hat y
  refine ⟨?_,fun k => ?_⟩
  · filter_upwards [hf] with ω hω
    refine Finite.of_finite_image ?_ routes_fst_inj
    rw [same_words]
    exact hω.image _
  · obtain ⟨h1,h2,-,h4⟩ := hk k
    simp only [Set.Icc.coe_one, one_mul] at h2 h4
    have hE : {ω | ∃ p ∈ R ω, k ≤ p.1.length} =
        {ω | ∃ p ∈ stickyPaths (N ω) allSticky a t y, k ≤ p.1.length} := by
      ext ω
      have hs := same_words r (N ω) (W ω) a t y
      constructor
      · rintro ⟨p,hp,hl⟩
        obtain ⟨p',hp',he⟩ := hs.subset ⟨p,hp,rfl⟩
        exact ⟨p',hp',by rwa [he]⟩
      · rintro ⟨p,hp,hl⟩
        obtain ⟨p',hp',he⟩ := hs.superset ⟨p,hp,rfl⟩
        exact ⟨p',hp',by rwa [he]⟩
    simp only [R, same_count]
    exact ⟨h1,h2,hE ▸ h4⟩

end TetrominoDeposition.Mix
