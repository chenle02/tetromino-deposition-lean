/-
Le Chen. Motion test: the straight test and the depth test read in a box.
The scores of the box are values of the measurable flow of its clocks and noise, started from
lines; a path that ends far away is seen by raising the start there. If the box shows no far path,
its paths are the true ones.
-/
module

public import TetrominoDeposition.Mix.LocalMotion.Read
public import TetrominoDeposition.Mix.NoiseExists
public import TetrominoDeposition.Mix.NoiseTarget

@[expose] public section
noncomputable section

open Function Set MeasureTheory

namespace TetrominoDeposition.Mix.LocalMotion

open Graphical (Counts Time Profile ring regular good)

variable {ρ : ℝ} {n m : Counts} {w u : Noise} {a b t : Time} {y : ℤ} {D : ℕ}

/-- Two cuts below all rings, with the same noise, give the same paths. -/
lemma route_cut (ha : ∀ z v, ring n z v → a < v) (hb : ∀ z v, ring n z v → b < v)
    (hw : ∀ z, w z a = w z b) {e : Bool} {t : Time} {x y : ℤ} {c : List ℤ} {q : ℝ}
    (p : NoiseRoute ρ n w a e t x c y q) : NoiseRoute ρ n w b e t x c y q := by
  have move {a b : Time} (hb : ∀ z v, ring n z v → b < v) {e : Bool} {t v : Time} {x : ℤ}
      (hr : ring n x v) (hv : v ∈ window e a t) : v ∈ window e b t := by
    cases e with
    | true => exact ⟨hb x v hr, hv.2⟩
    | false => exact ⟨hb x v hr, hv.2⟩
  induction p with
  | @stop e t x no =>
    rw [hw x]
    exact .stop fun v hv hr => no v (move ha hr hv) hr
  | step hs hr hl hc _ ih =>
    exact .step (move hb hr hs) hr (fun v hv hv' => hl v (move ha hv' hv) hv') hc ih

/-- The flow of the clocks of a box is the largest value over its paths. -/
lemma box_flow {Z : Set ℤ} (hat : a ≤ t) (hn : good n) (hw : ∀ i, IsCadlag (w i))
    (f : Profile ℝ) (y : ℤ) :
    IsGreatest ((fun p : List ℤ × ℤ × ℝ => f p.2.1 + p.2.2) ''
      noiseRoutes ρ (cutCounts Z a t n) (cutNoise Z a t w) a t y)
      (noiseFlow ρ (cutCounts Z a t n, cutNoise Z a t w, f) y t) := by
  have h := (flow_value (cut_good (Z := Z) hat hn) (cutNoise_cadlag (Z := Z) hat hw)
    ρ f t y).greatest.2
  have r1 (z : ℤ) (v : Time) (hr : ring (cutCounts Z a t n) z v) : a < v :=
    ((cut_ring hat hn.1).mp hr).2.1.1
  have r0 (z : ℤ) (v : Time) (hr : ring (cutCounts Z a t n) z v) : 0 < v := hr.1
  have e (z : ℤ) : cutNoise Z a t w z 0 = cutNoise Z a t w z a := by
    by_cases hz : z ∈ Z
    · rw [cutNoise_in hz, cutNoise_in hz, clamp_below hat (show (0 : Time) ≤ a from a.2),
        clamp_below hat le_rfl]
    · rw [cutNoise_out hz, cutNoise_out hz]
  have same : {p : List ℤ × ℤ × ℝ | NoiseRoute ρ (cutCounts Z a t n) (cutNoise Z a t w) 0 true t y
      p.1 p.2.1 p.2.2} = noiseRoutes ρ (cutCounts Z a t n) (cutNoise Z a t w) a t y :=
    Set.ext fun p => ⟨route_cut r0 r1 e, route_cut r1 r0 fun z => (e z).symm⟩
  rwa [same] at h

/-- Some path of the window ends at distance at least D from y. -/
def Far (ρ : ℝ) (n : Counts) (w : Noise) (a t : Time) (y : ℤ) (D : ℕ) : Prop :=
  ∃ p ∈ noiseRoutes ρ n w a t y, (D : ℤ) ≤ |p.2.1 - y|

lemma Agree.symm {o : ℤ} (h : Agree o D a b n m w u) : Agree o D a b m n u w := fun z hz =>
  ⟨fun v hv => ((h z hz).1 v hv).symm, fun s hs => ((h z hz).2 s hs).symm⟩

lemma route_or_far (h : Agree y D a t n m w u) (hm : regular m) (hw : ∀ i, IsCadlag (w i))
    (hu : ∀ i, IsCadlag (u i)) (hat : a ≤ t) {p : List ℤ × ℤ × ℝ}
    (hp : p ∈ noiseRoutes ρ n w a t y) : p ∈ noiseRoutes ρ m u a t y ∨ Far ρ m u a t y D := by
  rcases route_transfer h hm hw hu hp hat (by simp) le_rfl (by simp) with g | ⟨c, z, q, g, hz⟩
  · exact .inl g
  · exact .inr ⟨(c, z, q), g, hz⟩

lemma far_iff (h : Agree y D a t n m w u) (hn : regular n) (hm : regular m)
    (hw : ∀ i, IsCadlag (w i)) (hu : ∀ i, IsCadlag (u i)) (hat : a ≤ t) :
    Far ρ n w a t y D ↔ Far ρ m u a t y D := by
  constructor
  · rintro ⟨p, hp, hz⟩
    exact (route_or_far h hm hw hu hat hp).elim (fun g => ⟨p, g, hz⟩) id
  · rintro ⟨p, hp, hz⟩
    exact (route_or_far h.symm hn hu hw hat hp).elim (fun g => ⟨p, g, hz⟩) id

lemma routes_eq (h : Agree y D a t n m w u) (hn : regular n) (hm : regular m)
    (hw : ∀ i, IsCadlag (w i)) (hu : ∀ i, IsCadlag (u i)) (hat : a ≤ t)
    (hf : ¬ Far ρ n w a t y D) : noiseRoutes ρ n w a t y = noiseRoutes ρ m u a t y := by
  have hf' := (far_iff (ρ := ρ) h hn hm hw hu hat).not.mp hf
  ext p
  exact ⟨fun hp => (route_or_far h hm hw hu hat hp).resolve_right hf',
    fun hp => (route_or_far h.symm hn hu hw hat hp).resolve_right hf⟩

/-- The start raised by M at distance at least D from y. -/
def raised (y : ℤ) (D M : ℕ) : Profile ℝ := fun z => if (D : ℤ) ≤ |z - y| then (M : ℝ) else 0

/-- The straight test and the depth test of clocks and noise. The speeds are given numbers. -/
def BoxBad (ρ : ℝ) (sp : ℝ → ℝ) (h ε r : ℝ) (t : Time) (y : ℤ) (D : ℕ) (n : Counts)
    (w : Noise) : Prop :=
  (∀ K : ℕ, ∃ M : ℕ, (K : ℝ) < noiseFlow ρ (n, w, raised y D M) y t) ∨
  ∃ v ∈ ({0, h, -h} : Finset ℝ),
    ε * r < |noiseFlow ρ (n, w, fun z => v * ((z : ℝ) - y)) y t - r * sp v|

lemma boxBad_measurable (ρ : ℝ) (sp : ℝ → ℝ) (h ε r : ℝ) (t : Time) (y : ℤ) (D : ℕ) :
    MeasurableSet {z : Counts × Noise | BoxBad ρ sp h ε r t y D z.1 z.2} := by
  have mf (f : Profile ℝ) : Measurable fun z : Counts × Noise => noiseFlow ρ (z.1, z.2, f) y t :=
    (noiseFlow_measurable ρ y t).comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have e : {z : Counts × Noise | BoxBad ρ sp h ε r t y D z.1 z.2} =
      (⋂ K : ℕ, ⋃ M : ℕ, {z | (K : ℝ) < noiseFlow ρ (z.1, z.2, raised y D M) y t}) ∪
        ⋃ v ∈ ({0, h, -h} : Finset ℝ), {z | ε * r <
          |noiseFlow ρ (z.1, z.2, fun x => v * ((x : ℝ) - y)) y t - r * sp v|} := by
    ext z
    simp only [BoxBad, mem_ofPred_eq, mem_union, mem_iInter, mem_iUnion, exists_prop]
  rw [e]
  refine (MeasurableSet.iInter fun K => MeasurableSet.iUnion fun M =>
    measurableSet_lt measurable_const (mf _)).union
      (Finset.measurableSet_biUnion _ fun v _ => measurableSet_lt measurable_const ?_)
  exact ((mf _).sub_const _).norm

/-- The box shows a far path exactly when raising the start there raises the flow for ever. -/
lemma far_flow {Z : Set ℤ} (hat : a ≤ t) (hn : good n) (hw : ∀ i, IsCadlag (w i)) (y : ℤ)
    (D : ℕ) :
    (∀ K : ℕ, ∃ M : ℕ, (K : ℝ) <
      noiseFlow ρ (cutCounts Z a t n, cutNoise Z a t w, raised y D M) y t) ↔
        Far ρ (cutCounts Z a t n) (cutNoise Z a t w) a t y D := by
  have g (M : ℕ) := box_flow (ρ := ρ) (Z := Z) hat hn hw (raised y D M) y
  constructor
  · intro H
    by_contra hf
    have bound (M : ℕ) : noiseFlow ρ (cutCounts Z a t n, cutNoise Z a t w, raised y D M) y t ≤
        noiseFlow ρ (cutCounts Z a t n, cutNoise Z a t w, raised y D 0) y t := by
      obtain ⟨p, hp, he⟩ := (g M).1
      have no : ¬ (D : ℤ) ≤ |p.2.1 - y| := fun h => hf ⟨p, hp, h⟩
      refine he.symm.le.trans (le_trans (le_of_eq ?_) ((g 0).2 ⟨p, hp, rfl⟩))
      simp [raised, no]
    obtain ⟨K, hK⟩ := exists_nat_ge
      (noiseFlow ρ (cutCounts Z a t n, cutNoise Z a t w, raised y D 0) y t)
    obtain ⟨M, hM⟩ := H K
    linarith [bound M]
  · rintro ⟨p, hp, hz⟩ K
    obtain ⟨M, hM⟩ := exists_nat_gt ((K : ℝ) - p.2.2)
    refine ⟨M, lt_of_lt_of_le ?_ ((g M).2 ⟨p, hp, rfl⟩)⟩
    simp only [raised, hz, ite_true]
    linarith

end TetrominoDeposition.Mix.LocalMotion
