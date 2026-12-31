/-
Le Chen. Proofs: the paths of the sticky layer are the routes of the
library when every mark is sticky, so the counts of Cell/CountPathClosure apply to them.
Shared by RedrawBound and the first two clauses of PathSum. Book, Chapter 4 E:sticky-depth.
Every declaration holds for any reward and noise.
-/
module

public import TetrominoDeposition.Mix.NoiseTarget
public import TetrominoDeposition.Statement
public import TetrominoDeposition.Cell.CountPathClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal

namespace TetrominoDeposition.Mix

open Graphical Cell

variable {n : Counts} {w : Noise} {r q q' : ℝ} {a t : Time} {e : Bool} {x y y' : ℤ}
  {cs : List ℤ}

lemma window_sub : window e a t ⊆ Ioc a t := by
  cases e
  · exact Ioo_subset_Ioc_self
  · exact subset_rfl

/-- The steps determine the site at the cut and the reward. -/
theorem NoiseRoute.unique (h : NoiseRoute r n w a e t x cs y q)
    (h' : NoiseRoute r n w a e t x cs y' q') : y = y' ∧ q = q' := by
  induction h generalizing y' q' with
  | stop _ => cases h' with
    | stop _ => exact ⟨rfl, rfl⟩
  | step hu hit last _ _ ih => cases h' with
    | step hu' hit' last' _ tail' =>
      obtain rfl := le_antisymm (last' _ hu hit) (last _ hu' hit')
      obtain ⟨rfl, rfl⟩ := ih tail'
      exact ⟨rfl, rfl⟩

lemma mem_letters {c : ℤ} : c ∈ letters ↔ c = -1 ∨ c = 0 ∨ c = 1 := by
  simp [letters]

lemma NoiseRoute.toRoute (h : NoiseRoute r n w a e t x cs y q) :
    ∃ z, Route n (marks allSticky) a x (window e a t) cs y z := by
  induction h with
  | stop no => exact ⟨_, .stop fun v hv hc => no v hv (cover_iff.mp hc)⟩
  | @step e t x u c rest y q hu hit last hc tail ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨_, .step hu ⟨hit, rfl⟩ ?_ (fun v hv hg => last v hv (cover_iff.mp hg)) ?_ hz⟩
    · simp [marks, (cell_data _).1]
    · simpa [marks, allSticky, (cell_data _).2, letters] using hc

lemma visit_of_noise (h : NoiseRoute r n w a e t x cs y q) :
    visitWord n a cs x (window e a t) := by
  induction h with
  | stop _ => trivial
  | step hu hit _ _ _ ih => exact ⟨_, hu, hit, ih⟩

lemma NoiseRoute.word (h : NoiseRoute r n w a e t x cs y q) :
    cs ∈ moveWords cs.length := by
  obtain ⟨z, hz⟩ := h.toRoute
  exact route_word hz

lemma NoiseRoute.site (h : NoiseRoute r n w a e t x cs y q) : y = x + cs.sum := by
  obtain ⟨z, hz⟩ := h.toRoute
  exact congrArg (fun p => p.2.1) (route_value hz)

/-- Every word that visits and then stops is a path. -/
lemma noise_of_visit (hn : regular n) {k : ℕ} (hc : cs ∈ moveWords k)
    (hv : visitWord n a cs x (window e a t)) (hs : ¬ visitWord n a (cs ++ [0]) x (window e a t)) :
    ∃ q, NoiseRoute r n w a e t x cs (x + cs.sum) q := by
  induction cs generalizing k x e t with
  | nil =>
    have no : ∀ v ∈ window e a t, ¬ ring n x v := fun v hv hr => hs ⟨v, hv, hr, trivial⟩
    exact ⟨_, by simpa using NoiseRoute.stop (r := r) (w := w) no⟩
  | cons c cs ih =>
    have hk := word_length hc
    subst hk
    obtain ⟨h₁, h₂⟩ := moveWords_cons.mp hc
    rcases last_or_none (w := window e a t) (t := t) hn (marks allSticky) x
      (fun _ h => (window_sub h).2) with no | ⟨u, i, g, l⟩
    · obtain ⟨u, hu, hr, -⟩ := hv
      exact (no u hu (cover_iff.mpr hr)).elim
    · rw [List.cons_append, visit_latest l] at hs
      rw [visit_latest l] at hv
      obtain ⟨q, hq⟩ := ih (e := false) h₂ hv hs
      have h := NoiseRoute.step (e := e) l.mem (cover_iff.mp l.covers)
        (fun v hv hr => l.maximal v hv (cover_iff.mpr hr)) (mem_letters.mp h₁) hq
      rw [add_assoc, ← List.sum_cons] at h
      exact ⟨_, h⟩

lemma noise_iff_visit (hn : regular n) :
    (∃ y q, NoiseRoute r n w a e t x cs y q) ↔ cs ∈ moveWords cs.length ∧
      visitWord n a cs x (window e a t) ∧ ¬ visitWord n a (cs ++ [0]) x (window e a t) := by
  constructor
  · rintro ⟨y, q, h⟩
    obtain ⟨z, hz⟩ := h.toRoute
    exact ⟨h.word, (complete_iff (t := t) hn window_sub h.word).mp ⟨_, _, hz⟩⟩
  · rintro ⟨hc, hv, hs⟩
    exact ⟨_, noise_of_visit hn hc hv hs⟩

lemma stream_all (hn : regular n) : stream true n allSticky = n := by
  funext i t
  have h := (decomposition n hn allSticky).1 i t
  have h0 : stream false n allSticky i t = 0 := by
    simp [stream, splitAt, splitCount, allSticky, hits]
  rwa [h0, add_zero] at h

lemma noise_iff_sticky (hn : regular n) :
    (∃ y q, NoiseRoute r n w a true t x cs y q) ↔
      wordValue x cs ∈ stickyPaths n allSticky a t x := by
  unfold stickyPaths
  rw [stream_all hn]
  constructor
  · rintro ⟨y, q, h⟩
    obtain ⟨z, hz⟩ := h.toRoute
    exact route_value hz ▸ hz
  · intro h
    exact (noise_iff_visit hn).mpr ⟨route_word h, (complete_iff hn subset_rfl (route_word h)).mp
      ⟨_, _, h⟩⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

/-- Rate-one clocks with every mark sticky. -/
lemma all_marked (h : RateOne P N) : MarkedClocks 1 P N (fun _ => allSticky) := by
  refine ⟨h, measurable_const, indepFun_const_right _ _, ?_, fun j => ⟨aemeasurable_const, ?_⟩⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases hS : ∀ i ∈ S, true ∈ sets i
    · have h1 : ∀ i ∈ S, (fun _ : Ω => allSticky i) ⁻¹' sets i = univ :=
        fun i hi => by ext; simpa [allSticky] using hS i hi
      rw [Finset.prod_congr rfl fun i hi => by rw [h1 i hi],
        iInter₂_congr fun i hi => h1 i hi]
      simp
    · push Not at hS
      obtain ⟨i, hi, hn⟩ := hS
      have h1 : (fun _ : Ω => allSticky i) ⁻¹' sets i = ∅ := by
        ext; simpa [allSticky] using hn
      rw [Finset.prod_eq_zero hi (by rw [h1, measure_empty])]
      exact measure_mono_null (iInter₂_subset i hi) (by rw [h1, measure_empty])
  · rw [bernoulliMeasure_one]
    exact Measure.map_const _ _ |>.trans (by simp [allSticky])

/-- The steps of the paths, as a set of words. -/
lemma fst_routes (hn : regular n) : Prod.fst '' noiseRoutes r n w a t x =
    Prod.fst '' stickyPaths n allSticky a t x := by
  ext cs
  constructor
  · rintro ⟨⟨cs, y, q⟩, h, rfl⟩
    exact ⟨_, (noise_iff_sticky hn).mp ⟨y, q, h⟩, rfl⟩
  · rintro ⟨⟨cs, y, q⟩, h, rfl⟩
    have h' : wordValue x cs ∈ stickyPaths n allSticky a t x := route_value h ▸ h
    obtain ⟨y, q, h⟩ := (noise_iff_sticky (r := r) (w := w) hn).mpr h'
    exact ⟨⟨cs, y, q⟩, h, rfl⟩

lemma fst_inj : InjOn Prod.fst (noiseRoutes r n w a t x) := by
  rintro ⟨cs, y, q⟩ h ⟨cs', y', q'⟩ h' (rfl : cs = cs')
  obtain ⟨rfl, rfl⟩ := NoiseRoute.unique h h'
  rfl

lemma fst_inj_sticky : InjOn Prod.fst (stickyPaths n allSticky a t x) := by
  rintro ⟨cs, y, q⟩ h ⟨cs', y', q'⟩ h' (rfl : cs = cs')
  exact (route_value h).trans (route_value h').symm

lemma count_eq (hn : regular n) (k : ℕ) :
    {p ∈ noiseRoutes r n w a t x | p.1.length = k}.ncard = stickyCount n allSticky a t x k := by
  have himg {β : Type} (S : Set (List ℤ × β)) :
      Prod.fst '' {p ∈ S | p.1.length = k} = {cs ∈ Prod.fst '' S | cs.length = k} := by
    ext cs; constructor
    · rintro ⟨p, ⟨h, hk⟩, rfl⟩; exact ⟨⟨p, h, rfl⟩, hk⟩
    · rintro ⟨⟨p, h, rfl⟩, hk⟩; exact ⟨p, ⟨h, hk⟩, rfl⟩
  have h1 : InjOn Prod.fst {p ∈ noiseRoutes r n w a t x | p.1.length = k} :=
    fst_inj.mono fun _ h => h.1
  have h2 : InjOn Prod.fst {p ∈ stickyPaths n allSticky a t x | p.1.length = k} :=
    fst_inj_sticky.mono fun _ h => h.1
  rw [stickyCount, ← h1.ncard_image, ← h2.ncard_image, himg, himg, fst_routes hn]

/-- E:sticky-depth for the paths of the sticky layer: finitely many paths, the mean number
with k steps, and the probability of k steps or more. These are the first two clauses of
`PathSum`, for any clocks of rate one and any noise. -/
theorem noise_count (h : RateOne P N) (W : Ω → Noise) (r : ℝ) (hat : a ≤ t) (y : ℤ) :
    let T := (t : ℝ) - a
    let R := fun ω => noiseRoutes r (N ω) (W ω) a t y
    (∀ᵐ ω ∂P, (R ω).Finite) ∧ ∀ k : ℕ,
      let C := fun ω => ({p ∈ R ω | p.1.length = k}.ncard : ℝ)
      Integrable C P ∧ (∫ ω, C ω ∂P) = Real.exp (-T) * (3 * T) ^ k / k.factorial ∧
      P.real {ω | ∃ p ∈ R ω, k ≤ p.1.length} ≤ (3 * T) ^ k / k.factorial := by
  intro T R
  have hp := pathCounts 1 (by simp) Ω P N _ (all_marked h) a t hat y
  obtain ⟨hf, hk, -⟩ := hp
  have hr := regular_ae h
  refine ⟨?_, fun k => ?_⟩
  · filter_upwards [hf, hr] with ω hω hn
    exact Finite.of_finite_image (fst_routes hn ▸ hω.image _) fst_inj
  · obtain ⟨hi, he, -, hl⟩ := hk k
    have hc : (fun ω => ({p ∈ R ω | p.1.length = k}.ncard : ℝ)) =ᵐ[P]
        fun ω => (stickyCount (N ω) allSticky a t y k : ℝ) := by
      filter_upwards [hr] with ω hn
      exact congrArg _ (count_eq hn k)
    refine ⟨hi.congr hc.symm, (integral_congr_ae hc).trans (he.trans (by simp [T])), ?_⟩
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
      (hl.trans_eq (by simp [T]))
    filter_upwards [hr] with ω hn
    rintro ⟨p, hp, hk⟩
    obtain ⟨p', hp', he⟩ := fst_routes hn ▸ mem_image_of_mem Prod.fst hp
    exact ⟨p', hp', he ▸ hk⟩

end TetrominoDeposition.Mix
