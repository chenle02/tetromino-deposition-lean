/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. Sum over
disjoint exterior cells using the three-slab product law. Adapted from Shells,
Interior.MiddleBad, Interior.MiddlePair, Interior.ExteriorSum, Interior.MiddleEvent.
-/
module

public import TetrominoDeposition.Sh.UprightInteriorProofServe

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior.BarIn

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

section MiddleBad

def Narrow (μ : Measure AxisZ) (s l b h δ : ℝ) (J : Set ℤ) : Prop :=
  ∀ m : ℕ, ∀ ends : Fin m → ℤ × ℤ,
    (∀ i, (ends i).1 ∈ J ∧ (ends i).2 ∈ J) →
    Uniform μ δ (Wide s l b (h/2) (.pairs ends))

variable {Ω : Type*} [MeasurableSpace Ω] {s l b h δ a t u U v V : ℝ}
  {J : Set ℤ} {k : ℕ} {L R : BandData}

lemma middle_bad (D : Data Ω) (hn : Narrow D.μ s l b h δ J)
    (m : Layer) (L R : BandData) (i : Indices L R) :
    ∃ E, LocalSet s (s+l) E ∧ D.μ.real E ≤ δ ∧
      ∀ X, RegularAxis X → ∀ z x, Serves s l b J L R X m z i → Serves s l b J L R X m x i →
        X ∉ E → |(z:ℝ)-x| ≤ h/2 := by
  obtain ⟨n,f,r,hf,hr⟩ := vertex_price_list (L.1.pos i.1) (R.1.pos i.2) J (L.2 i.1) (R.2 i.2)
  obtain ⟨E,he,hl⟩ := local_wide s l b (h/2) (.pairs f) r
  refine ⟨E,hl,uniform_reads D (hn n f hf) he,?_⟩
  rintro X hx _ _ ⟨p,hp,hu,rfl⟩ ⟨q,hq,hv,rfl⟩ hout
  unfold prices at hp hq
  rw [hr] at hp hq
  exact le_of_not_gt fun hd => hout ((he.2 X hx).mpr ⟨m,p,q,hp,hq,hu,hv,hd⟩)

open scoped Classical in
def GoodMiddle (a t s l y w b h : ℝ) (J : Set ℤ) (k : ℕ) (L R : BandData) (X : AxisZ) : Prop :=
  (∀ z ∈ Mid a t y w b X, 1 ≤ ∑ i : Indices L R,
      if Serves s l b J L R X (middle a t) z i then weights L.1 R.1 i else 0) →
    Covered (2*k*k) h (Mid a t y w b X)

lemma middle_weight (D : Data Ω) (hn : Narrow D.μ s l b h (δ/(2*(k:ℝ)*k)) J)
    (hk : 0 < k) (hδ : 0 < δ) (hh : 0 < h)
    (hl : L.1.Fits u U J k) (hr : R.1.Fits v V J k) (a t y w : ℝ) :
    ∃ E, LocalSet s (s+l) E ∧ D.μ.real E ≤ δ ∧
      ∀ X, RegularAxis X → X ∉ E → GoodMiddle a t s l y w b h J k L R X := by
  choose A ha hb hc using middle_bad D hn (middle a t) L R
  obtain ⟨E,he,hd,hw⟩ := weighted_event L.1 R.1 hk hl hr hδ A (fun i => ⟨ha i,hb i⟩)
  refine ⟨E,he,hd,fun X hx ho hy => weighted_cover L.1 R.1 hk hl hr h hh _
    (Serves s l b J L R X (middle a t)) (fun i => X ∈ A i) hy ?_ (hw X ho)⟩
  exact fun z _ x _ i => hc i X hx z x

end MiddleBad

section MiddlePair

variable {Ω : Type*} [MeasurableSpace Ω] {s l b h δ a t u U v V : ℝ}
  {J : Set ℤ} {k : ℕ}

lemma cutPair (g : MiddleCuts a t u U v V s l) (D : Data Ω)
    (hn : Narrow D.μ s l b h (δ/(2*(k:ℝ)*k)) J)
    (hk : 0 < k) (hδ : 0 < δ) (hh : 0 < h)
    (speed d y w : ℝ) (L R : BandData) :
    ∃ E, LocalSet s (s+l) E ∧ D.μ.real E ≤ δ ∧
      ∀ X, Cutting X → FiniteSearch X → RegularAxis X →
        Match u U speed d id (fun _ => before s) J k L X →
        Match v V speed d (fun _ => after (s+l)) id J k R X →
        (∀ p, Own a t y w b X p → OnBands u U v V speed d J X p) →
        X ∉ E → Covered (2*k*k) h (Mid a t y w b X) := by
  by_cases hfit : L.1.Fits u U J k ∧ R.1.Fits v V J k
  · obtain ⟨E,he,hd,hw⟩ := middle_weight D hn hk hδ hh hfit.1 hfit.2 a t y w
    refine ⟨E,he,hd,fun X hx hf hr hl hh' hp ho => hw X hr ho ?_⟩
    rintro z ⟨p,hp',rfl⟩
    exact cutServes g hx hf hl hh' hp' (hp _ hp')
  · refine ⟨∅,⟨MeasurableSet.empty,fun _ _ _ _ _ => rfl⟩,?_,?_⟩
    · simpa using hδ.le
    · intro _ _ _ _ hl hr
      exact (hfit ⟨hl.1,hr.1⟩).elim

end MiddlePair

section ExteriorSum

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

lemma exterior_test (D : Data Ω) : ExteriorTest D.μ := by
  intro ι κ _ _ a b c d δ ha hb hc hδ L R E hl hr he
  let A (p : ι × κ) := L p.1 ∩ R p.2
  let F (p : ι × κ) := A p ∩ E p.1 p.2
  have hm (p) : MeasurableSet (A p) := (hl.1 _).1.inter (hr.1 _).1
  have hs : (∑' p, D.μ (A p)) ≤ 1 := by
    rw [← measure_univ (μ := D.μ)]
    refine Selected.patch_tsum (g := D.read) (M := D.law) ⟨D.meas,rfl⟩
      univ MeasurableSet.univ A hm (fun _ => subset_univ _) ?_
    filter_upwards [D.support] with ω hω p q hp hq
    exact Prod.ext (hl.2 _ hω.1 _ _ hp.1 hq.1) (hr.2 _ hω.1 _ _ hp.2 hq.2)
  have hf (p) : D.μ (F p) ≤ D.μ (A p) * ENNReal.ofReal δ := by
    unfold F A
    rw [exterior_law D.clocks ha hb hc (hl.1 _) (hr.1 _) (he _ _).1]
    exact mul_le_mul_of_nonneg_left
      ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ).mpr (he _ _).2) bot_le
  have hu : (⋃ i, ⋃ j, L i ∩ R j ∩ E i j) = ⋃ p, F p := by
    ext X
    simp only [mem_iUnion,Prod.exists,F,A]
  rw [hu,measureReal_def]
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ).mp
  refine (measure_iUnion_le _).trans ((tsum_le_tsum hf).trans ?_)
  rw [ENNReal.tsum_mul_right]
  exact (mul_le_mul_of_nonneg_right hs bot_le).trans_eq (one_mul _)

end ExteriorSum

section MiddleEvent

variable {Ω : Type*} [MeasurableSpace Ω] {s l b h δ a t u U v V : ℝ}
  {J : Set ℤ} {k : ℕ}

lemma cutEvent (g : MiddleCuts a t u U v V s l) (D : Data Ω)
    (hn : Narrow D.μ s l b h (δ/(2*(k:ℝ)*k)) J)
    (hk : 0 < k) (hδ : 0 < δ) (hh : 0 < h) (hj : J.Finite)
    (speed d y w : ℝ) :
    ∃ E, MeasurableSet E ∧ D.μ.real E ≤ δ ∧
      ∀ X, Cutting X → FiniteSearch X → RegularAxis X →
        Light u U speed d J X k → Light v V speed d J X k →
        (∀ p, Own a t y w b X p → OnBands u U v V speed d J X p) →
        X ∉ E → Covered (2*k*k) h (Mid a t y w b X) := by
  obtain ⟨L,hl,h₁,h₂⟩ := wingCells g.early hj speed d k
  obtain ⟨R,hr,h₃,h₄⟩ := wingCells g.late hj speed d k
  choose E he hb hw using cutPair g D hn hk hδ hh speed d y w
  have hs := g.start.trans (g.first.trans g.gap)
  have ht := g.gap'.trans (g.last.trans g.stop)
  have h := exterior_test D hs (g.pre.trans g.post) ht hδ.le L R E hl hr
    (fun i j => ⟨he i j,hb i j⟩)
  refine ⟨_,MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    (((hl.1 i).1.inter (hr.1 j).1).inter (he i j).1),h,?_⟩
  intro X hc hf hx hL hR hp ho
  obtain ⟨i,hi⟩ := h₂ X hx hc hf hL
  obtain ⟨j,hj⟩ := h₄ X hx hc hf hR
  exact hw i j X hc hf hx (h₁ X hx i hi) (h₃ X hx j hj) hp
    (fun hh => ho (mem_iUnion₂.mpr ⟨i,j,⟨hi,hj⟩,hh⟩))

end MiddleEvent

end TetrominoDeposition.Shells.Interior.BarIn
