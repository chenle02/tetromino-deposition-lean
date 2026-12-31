/-
Le Chen. Unit (iii) AffineTails: window ring-free facts for `maxScore` and
`wScoreR` used by exact first-passage cuts. Between ring times of the finite
cone anchor set at global horizon `s`, window scores are unchanged when the
right endpoint moves across a ring-free interval, are linear with slope given
by the centring velocity, and vanish up to drift on tiny ring-free windows.
-/
module

public import TetrominoDeposition.Speed.AffineTails.ProcMax
public import TetrominoDeposition.Speed.AffineTails.MaxTest

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

universe v

lemma scoreDepth_le_of_time_le {n : Counts} (he : exactDepth n) {y : ℤ} {t' s : Time}
    (hts : t' ≤ s) :
    scoreDepth n y (initialWindow t') .output ≤ scoreDepth n y (initialWindow s) .output := by
  have hmem : series n (0 : Time) outputs inputs (scoreDepth n y (initialWindow t') .output) y
      (Ioc (0 : Time) t') := by
    exact (he .output outputs inputs (0 : Time) t' (bot_le : (0 : Time) ≤ t') y _).mpr (le_refl _)
  have hser : series n (0 : Time) outputs inputs (scoreDepth n y (initialWindow t') .output) y
      (Ioc (0 : Time) s) := by
    exact series_start_mono hmem (le_refl (0 : Time)) (fun v hv => ⟨hv.1, le_trans hv.2 hts⟩)
  exact (he .output outputs inputs (0 : Time) s (bot_le : (0 : Time) ≤ s) y _).mp hser

lemma ringTimesSet_mono_time {n : Counts} (he : exactDepth n) {s t : Time} {J : Finset ℤ} (hts : t ≤ s) :
    ringTimesSet n t J ⊆ ringTimesSet n s J := by
  rintro r ⟨tv, ⟨htv, a₀, haA, hring⟩, rfl⟩
  rw [coneAnchors, Finset.mem_biUnion] at haA
  obtain ⟨y, hyJ, hyIc⟩ := haA
  rw [Finset.mem_Icc] at hyIc
  have hsc : scoreDepth n y (initialWindow t) .output ≤ scoreDepth n y (initialWindow s) .output :=
    scoreDepth_le_of_time_le he hts
  have hB4 : (4 : ℤ) * scoreDepth n y (initialWindow t) .output ≤
      4 * scoreDepth n y (initialWindow s) .output := by omega
  have haC : a₀ ∈ coneAnchors n s J := by
    apply coneAnchors_mem hyJ
    rw [abs_le]
    omega
  refine ⟨tv, ⟨le_trans htv hts, a₀, haC, hring⟩, rfl⟩

lemma lineScore_instant_at {n : Counts} {b : Marks} {y : ℤ} (hn : good n) (t : Time) (u : ℝ) :
    lineScore n b y (⟨(t, t), le_rfl⟩ : Window) .output u = 0 := by
  have hzero : ∀ v ∈ pay .output u '' choices n b y (⟨(t, t), le_rfl⟩ : Window) .output, v = 0 := by
    rintro v ⟨⟨i, q⟩, hmem, rfl⟩
    have hpass : passage n b t t (y + i) y = (↑q : WithBot ℤ) := by
      simpa [choices, EndFixed.start, EndFixed.finish] using hmem
    rw [passage_instant hn] at hpass
    by_cases hxy : y + i = y
    · rw [ite_eq_left hxy] at hpass
      have hq : (0 : ℤ) = q := WithBot.coe_inj.mp hpass
      have hi : i = 0 := by omega
      subst hi
      subst hq
      simp [pay, EndFixed.start, EndFixed.finish]
    · rw [ite_eq_right hxy] at hpass
      exact (WithBot.bot_ne_coe hpass).elim
  have hnonempty : (pay .output u '' choices n b y (⟨(t, t), le_rfl⟩ : Window) .output).Nonempty := by
    obtain ⟨q, hq, _⟩ := zero_choice hn b y (⟨(t, t), le_rfl⟩ : Window) .output
    exact ⟨_, ⟨(0 : ℤ), q⟩, hq, rfl⟩
  have hBdd : BddAbove (pay .output u '' choices n b y (⟨(t, t), le_rfl⟩ : Window) .output) :=
    ⟨0, fun v hv => le_of_eq (hzero v hv)⟩
  unfold lineScore
  apply le_antisymm
  · exact csSup_le hnonempty (fun v hv => le_of_eq (hzero v hv))
  · have hmem : ((0 : ℤ), (0 : ℤ)) ∈ choices n b y (⟨(t, t), le_rfl⟩ : Window) .output := by
      simp [choices, EndFixed.start, EndFixed.finish, passage_instant hn]
    have h0mem : (0 : ℝ) ∈ pay .output u '' choices n b y (⟨(t, t), le_rfl⟩ : Window) .output := by
      refine ⟨_, hmem, ?_⟩
      simp [pay, EndFixed.start, EndFixed.finish]
    exact le_csSup hBdd h0mem

/-- Ring times in `(t1, t2]` on anchors of `coneAnchors n s J` (`t2 ≤ s`) avoid
passage changes on windows `(a, t]` for `y ∈ J` with right ends `t1` or `t2`. -/
lemma passage_eq_right_end {n : Counts} {b : Marks} {s t1 t2 a : Time} {J : Finset ℤ}
    (hn : good n) (he : exactDepth n) (ha : a ≤ t1) (ht12 : t1 ≤ t2) (ht2s : t2 ≤ s)
    (hno : ∀ r ∈ ringTimesSet n s J, ¬ ((t1 : ℝ) < r ∧ r ≤ (t2 : ℝ))) :
    ∀ (x y : ℤ), y ∈ J →
      passage n b a t1 x y = passage n b a t2 x y := by
  intro x y hyJ
  have hfree_all : ∀ (z y : ℤ), y ∈ J → ∀ v : Time, t1 < v → v ≤ t2 → ∀ a₀ : ℤ,
      |a₀ - y| ≤ (4 * (scoreDepth n y (initialWindow t2) .output : ℤ) + 4) → ¬ ring n a₀ v := by
    intro z y hyJ v hv1 hv2 a₀ ha₀ hring
    have hsc : scoreDepth n y (initialWindow t2) .output ≤ scoreDepth n y (initialWindow s) .output :=
      scoreDepth_le_of_time_le he ht2s
    have haA : a₀ ∈ coneAnchors n s J := by
      apply coneAnchors_mem hyJ
      have h4 : (4 : ℤ) * scoreDepth n y (initialWindow t2) .output ≤
          4 * scoreDepth n y (initialWindow s) .output := by omega
      omega
    have hv_mem : (v : ℝ) ∈ ringTimesSet n s J := by
      refine ⟨v, ⟨le_trans hv2 ht2s, a₀, haA, hring⟩, rfl⟩
    have h1 : ((t1 : ℝ)) < (v : ℝ) := by exact_mod_cast hv1
    have h2 : (v : ℝ) ≤ ((t2 : ℝ)) := by exact_mod_cast hv2
    exact hno (v : ℝ) hv_mem ⟨h1, h2⟩
  have hbridge : ∀ (z y : ℤ), y ∈ J → passage n b t1 t2 z y =
      (if z = y then (0 : WithBot ℤ) else ⊥) := by
    intro z y hyJ
    rw [passage_eq_of_ring_free he ht12 le_rfl (hfree_all z y hyJ), passage_instant hn]
  have hg2 : IsGreatest (range fun z => passage n b a t1 x z + passage n b t1 t2 z y)
      (passage n b a t1 x y) := by
    constructor
    · refine ⟨y, ?_⟩
      show passage n b a t1 x y + passage n b t1 t2 y y = passage n b a t1 x y
      rw [hbridge y y hyJ, ite_eq_left rfl, add_zero]
    · rintro v ⟨z, rfl⟩
      dsimp only
      by_cases hzy : z = y
      · subst z
        rw [hbridge y y hyJ, ite_eq_left rfl, add_zero]
      · rw [hbridge z y hyJ, ite_eq_right hzy]
        simp
  have hg1 := cut_max (n := n) (b := b) (s := a) (r := t1) (t := t2) (x := x) (y := y) hn ha ht12
  exact hg2.unique hg1

section Scores
variable {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
  {N : S → Counts} {B : S → Bits} {read : Counts × Marks → ScoreField} {J : Finset ℤ}

lemma lScoreR_eq_right_end (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (u ν θ : ℝ) (y : ℤ) (ω : S) (hgood : good (N ω)) (he : exactDepth (N ω))
    {s t1 t2 : Time} {x : ℝ} (hx0 : 0 ≤ x) (hxt1 : x ≤ (t1 : ℝ)) (ht12 : t1 ≤ t2) (ht2s : t2 ≤ s)
    (hno : ∀ r ∈ ringTimesSet (N ω) s J, ¬ ((t1 : ℝ) < r ∧ r ≤ (t2 : ℝ)))
    (hyJ : y ∈ J) :
    lScoreR P N B read u ν θ y (wCT (Real.toNNReal x) t1) ω =
      lScoreR P N B read u ν θ y (wCT (Real.toNNReal x) t2) ω := by
  have hx20 : (Real.toNNReal x : Time) ≤ t1 := by
    apply (NNReal.coe_le_coe).mp
    rw [Real.coe_toNNReal x hx0]
    exact hxt1
  have hx2 : (Real.toNNReal x : Time) ≤ t2 := le_trans hx20 ht12
  have ht1t : t1 ≤ (s : Time) := le_trans ht12 ht2s
  have hw1 : wCT (Real.toNNReal x) t1 =
      (⟨(Real.toNNReal x, t1), hx20⟩ : Window) := by
    apply Subtype.ext
    apply Prod.ext
    · exact min_eq_left hx20
    · rfl
  have hw2 : wCT (Real.toNNReal x) t2 =
      (⟨(Real.toNNReal x, t2), hx2⟩ : Window) := by
    apply Subtype.ext
    apply Prod.ext
    · exact min_eq_left hx2
    · rfl
  have hpass := passage_eq_right_end (n := N ω) (b := marks (B ω)) (s := s) (t1 := t1) (t2 := t2)
    (a := Real.toNNReal x) (J := J) hgood he hx20 ht12 ht2s hno
  rw [hw1, hw2]
  have hchoice : choices (N ω) (marks (B ω)) y
      (⟨(Real.toNNReal x, t1), hx20⟩ : Window) .output =
      choices (N ω) (marks (B ω)) y (⟨(Real.toNNReal x, t2), hx2⟩ : Window) .output := by
    ext ⟨i, q⟩
    simp only [choices, Set.mem_ofPred_eq, EndFixed.start, EndFixed.finish]
    rw [hpass (y + i) y hyJ]
  rw [lScoreR_eq_lineScore hread_eq u ν θ y _ ω hgood he,
    lScoreR_eq_lineScore hread_eq u ν θ y _ ω hgood he]
  unfold lineScore
  rw [hchoice]

/-- `wScoreR` difference when the window right end moves from `t1` to `t2`
across a ring-free interval `(t1, t2]`: value at `t2` minus value at `t1`. -/
lemma wScoreR_right_diff (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (u ν θ : ℝ) (y : ℤ) (ω : S) (hgood : good (N ω)) (he : exactDepth (N ω))
    {s t1 t2 : Time} {x : ℝ} (hx0 : 0 ≤ x) (hxt1 : x ≤ (t1 : ℝ)) (ht12 : t1 ≤ t2) (ht2s : t2 ≤ s)
    (hno : ∀ r ∈ ringTimesSet (N ω) s J, ¬ ((t1 : ℝ) < r ∧ r ≤ (t2 : ℝ)))
    (hyJ : y ∈ J) :
    wScoreR P N B read u ν θ y (wCT (Real.toNNReal x) t2) ω -
      wScoreR P N B read u ν θ y (wCT (Real.toNNReal x) t1) ω =
      (((t1 : ℝ)) - ((t2 : ℝ))) * (velocity P N (marks ∘ B) u + ν * θ) := by
  have hl := lScoreR_eq_right_end (P := P) (N := N) (B := B) (read := read) hread_eq u ν θ y ω hgood he hx0 hxt1 ht12 ht2s hno hyJ
  have ht12R : (t1 : ℝ) ≤ (t2 : ℝ) := by exact_mod_cast ht12
  have hx2t : x ≤ (t2 : ℝ) := le_trans hxt1 ht12R
  have h1w := wCT_coe_of_le (t := t1) hx0 hxt1
  have h2w := wCT_coe_of_le (t := t2) hx0 hx2t
  rw [wScoreR_eq_lScoreR_sub, wScoreR_eq_lScoreR_sub]
  rw [show lScoreR P N B read u ν θ y (wCT (Real.toNNReal x) t2) ω =
      lScoreR P N B read u ν θ y (wCT (Real.toNNReal x) t1) ω from hl.symm]
  rw [h1w, h2w]
  ring

/-- Lipschitz estimate for `maxScore` under a right-end change on a ring-free
interval: `|M(t2, x) - M(t1, x)| ≤ (t2 - t1) * G`. -/
lemma abs_maxScore_right_diff_le (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (u ν : ℝ) {J : Finset ℤ} {Θ : Finset ℝ} (hJne : J.Nonempty) (hΘne : Θ.Nonempty)
    (ω : S) (hgood : good (N ω)) (he : exactDepth (N ω))
    {s t1 t2 : Time} {x : ℝ} (hx0 : 0 ≤ x) (hxt1 : x ≤ (t1 : ℝ)) (ht12 : t1 ≤ t2) (ht2s : t2 ≤ s)
    (hno : ∀ r ∈ ringTimesSet (N ω) s J, ¬ ((t1 : ℝ) < r ∧ r ≤ (t2 : ℝ)))
    {G : ℝ} (hG : ∀ θ ∈ Θ, |velocity P N (marks ∘ B) u + ν * θ| ≤ G) :
    |maxScore P N B read u ν J Θ t2 x ω - maxScore P N B read u ν J Θ t1 x ω| ≤
      (((t2 : ℝ)) - ((t1 : ℝ))) * G := by
  have ht12R : (t1 : ℝ) ≤ (t2 : ℝ) := by exact_mod_cast ht12
  have hdiff : ∀ (y : ℤ), y ∈ J → ∀ θ : ℝ, θ ∈ Θ →
      wScoreR P N B read u ν θ y (wCT (Real.toNNReal x) t2) ω -
        wScoreR P N B read u ν θ y (wCT (Real.toNNReal x) t1) ω ≤
          (((t2 : ℝ)) - ((t1 : ℝ))) * G ∧
      wScoreR P N B read u ν θ y (wCT (Real.toNNReal x) t1) ω -
        wScoreR P N B read u ν θ y (wCT (Real.toNNReal x) t2) ω ≤
          (((t2 : ℝ)) - ((t1 : ℝ))) * G := by
    intro y hy θ hθ
    have heq := wScoreR_right_diff (P := P) (N := N) (B := B) (read := read) hread_eq u ν θ y ω hgood he hx0 hxt1 ht12 ht2s hno hy
    have heq2 : wScoreR P N B read u ν θ y (wCT (Real.toNNReal x) t1) ω -
        wScoreR P N B read u ν θ y (wCT (Real.toNNReal x) t2) ω =
        (((t2 : ℝ)) - ((t1 : ℝ))) * (velocity P N (marks ∘ B) u + ν * θ) := by linarith
    have hgl := abs_le.mp (hG θ hθ)
    have hnon : (0 : ℝ) ≤ ((t2 : ℝ)) - ((t1 : ℝ)) := by linarith
    constructor
    · rw [heq]
      nlinarith [mul_le_mul_of_nonneg_left hgl.1 hnon]
    · rw [heq2]
      nlinarith [mul_le_mul_of_nonneg_left hgl.1 hnon]
  have h1 : maxScore P N B read u ν J Θ t2 x ω - maxScore P N B read u ν J Θ t1 x ω ≤
      (((t2 : ℝ)) - ((t1 : ℝ))) * G := by
    have hle : maxScore P N B read u ν J Θ t2 x ω ≤
        maxScore P N B read u ν J Θ t1 x ω + (((t2 : ℝ)) - ((t1 : ℝ))) * G := by
      apply maxScore_le_of hJne hΘne
      intro y hy θ hθ
      have hd := (hdiff y hy θ hθ).1
      have hl : wScoreR P N B read u ν θ y (wCT (Real.toNNReal x) t1) ω ≤
          maxScore P N B read u ν J Θ t1 x ω := le_maxScore hy hθ
      linarith
    linarith
  have h2 : maxScore P N B read u ν J Θ t1 x ω - maxScore P N B read u ν J Θ t2 x ω ≤
      (((t2 : ℝ)) - ((t1 : ℝ))) * G := by
    have hle : maxScore P N B read u ν J Θ t1 x ω ≤
        maxScore P N B read u ν J Θ t2 x ω + (((t2 : ℝ)) - ((t1 : ℝ))) * G := by
      apply maxScore_le_of hJne hΘne
      intro y hy θ hθ
      have hd := (hdiff y hy θ hθ).2
      have hl : wScoreR P N B read u ν θ y (wCT (Real.toNNReal x) t2) ω ≤
          maxScore P N B read u ν J Θ t2 x ω := le_maxScore hy hθ
      linarith
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- Cut change Lipschitz for `maxScore` on a fixed window end `t` and a ring-free
interval `(x1, x2]`: `|M(t, x2) - M(t, x1)| ≤ (x2 - x1) * G`. -/
lemma abs_maxScore_cut_diff_le (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (u ν : ℝ) {J : Finset ℤ} {Θ : Finset ℝ} (hJne : J.Nonempty) (hΘne : Θ.Nonempty)
    (ω : S) (hgood : good (N ω)) (he : exactDepth (N ω)) (hreg : regular (N ω))
    {s t : Time} {x1 x2 : ℝ} (hx10 : 0 ≤ x1) (h12 : x1 ≤ x2) (hx2t : x2 ≤ (t : ℝ))
    (hts : t ≤ s)
    (hno : ∀ r ∈ ringTimesSet (N ω) s J, ¬ (x1 < r ∧ r ≤ x2))
    {G : ℝ} (hG : ∀ θ ∈ Θ, |velocity P N (marks ∘ B) u + ν * θ| ≤ G) :
    |maxScore P N B read u ν J Θ t x2 ω - maxScore P N B read u ν J Θ t x1 ω| ≤ (x2 - x1) * G := by
  have hno_t : ∀ r ∈ ringTimesSet (N ω) t J, ¬ (x1 < r ∧ r ≤ x2) :=
    fun r hr => hno r (ringTimesSet_mono_time he hts hr)
  have hsub := maxScore_sub_le_of_no_ring (P := P) (N := N) (B := B) (read := read)
    hread_eq u ν hJne hΘne hgood he hreg hx10 h12 hx2t hno_t hG
  have hG' : ∀ θ ∈ Θ, |velocity P N (marks ∘ B) u + ν * θ| ≤ G := hG
  have hswap : maxScore P N B read u ν J Θ t x2 ω - maxScore P N B read u ν J Θ t x1 ω ≤
      (x2 - x1) * G := by
    have hle : maxScore P N B read u ν J Θ t x2 ω ≤
        maxScore P N B read u ν J Θ t x1 ω + (x2 - x1) * G := by
      apply maxScore_le_of hJne hΘne
      intro y hy θ hθ
      have hsubw := wScoreR_sub_eq_on_no_ring (P := P) (N := N) (B := B) (read := read)
        hread_eq u ν θ hgood he hreg hx10 h12 hx2t hno_t hy
      have hl1 : wScoreR P N B read u ν θ y (wCT (Real.toNNReal x1) t) ω ≤
          maxScore P N B read u ν J Θ t x1 ω := le_maxScore hy hθ
      have hgl := abs_le.mp (hG' θ hθ)
      have hnn : (0 : ℝ) ≤ x2 - x1 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hgl.2 hnn]
    linarith
  rw [abs_le]
  constructor <;> linarith


lemma maxScore_le_of_left_ringfree (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (u ν : ℝ) {J : Finset ℤ} {Θ : Finset ℝ} (hJne : J.Nonempty) (hΘne : Θ.Nonempty)
    (ω : S) (hgood : good (N ω)) (he : exactDepth (N ω))
    {s t : Time} {a x : ℝ} (hx0 : 0 ≤ x) (hax : a ≤ x) (hxt : x ≤ (t : ℝ)) (hts : t ≤ s)
    (hno : ∀ r ∈ ringTimesSet (N ω) s J, ¬ (a < r ∧ r ≤ (t : ℝ)))
    {G : ℝ} (hG : ∀ θ ∈ Θ, |velocity P N (marks ∘ B) u + ν * θ| ≤ G) :
    maxScore P N B read u ν J Θ t x ω ≤ (((t : ℝ)) - x) * G := by
  have hct : (Real.toNNReal x : Time) ≤ t := by
    apply (NNReal.coe_le_coe).mp
    rw [Real.coe_toNNReal x hx0]
    exact hxt
  have hw_explicit : wCT (Real.toNNReal x) t = (⟨(Real.toNNReal x, t), hct⟩ : Window) := by
    apply Subtype.ext
    apply Prod.ext
    · exact min_eq_left hct
    · rfl
  have hlscore : ∀ (y : ℤ), y ∈ J → ∀ θ : ℝ, lScoreR P N B read u ν θ y (wCT (Real.toNNReal x) t) ω = 0 := by
    intro y hy θ
    rw [lScoreR_eq_lineScore hread_eq u ν θ y _ ω hgood he, hw_explicit]
    have hchoices : choices (N ω) (marks (B ω)) y (⟨(Real.toNNReal x, t), hct⟩ : Window) .output =
        choices (N ω) (marks (B ω)) y (⟨(t, t), le_rfl⟩ : Window) .output := by
      ext ⟨i, q⟩
      simp only [choices, Set.mem_ofPred_eq, EndFixed.start, EndFixed.finish]
      have heq1 : passage (N ω) (marks (B ω)) (Real.toNNReal x) t (y + i) y =
          passage (N ω) (marks (B ω)) t t (y + i) y := by
        apply passage_eq_of_ring_free he hct le_rfl
        intro v hv1 hv2 a₀ ha₀ hring
        have haC : a₀ ∈ coneAnchors (N ω) t J := by
          apply coneAnchors_mem hy
          have hsc : scoreDepth (N ω) y (initialWindow t) .output ≤
              scoreDepth (N ω) y (initialWindow t) .output := le_refl _
          omega
        have hvr_t : (v : ℝ) ∈ ringTimesSet (N ω) t J := ⟨v, ⟨hv2, a₀, haC, hring⟩, rfl⟩
        have hvr_s : (v : ℝ) ∈ ringTimesSet (N ω) s J := ringTimesSet_mono_time he hts hvr_t
        have h1 : x < (v : ℝ) := by
          have h1' : ((Real.toNNReal x : Time) : ℝ) < (v : ℝ) := by exact_mod_cast hv1
          rwa [Real.coe_toNNReal x hx0] at h1'
        have h2 : (v : ℝ) ≤ (t : ℝ) := by exact_mod_cast hv2
        exact hno (v : ℝ) hvr_s ⟨lt_of_le_of_lt hax h1, h2⟩
      rw [heq1]
    unfold lineScore
    rw [hchoices]
    exact lineScore_instant_at hgood t (u + θ)
  have hwR : ∀ (y : ℤ), y ∈ J → ∀ θ : ℝ, θ ∈ Θ →
      wScoreR P N B read u ν θ y (wCT (Real.toNNReal x) t) ω ≤ (((t : ℝ)) - x) * G := by
    intro y hy θ hθ
    rw [wScoreR_eq_lScoreR_sub, hlscore y hy θ, hw_explicit]
    have hGabs := hG θ hθ
    have hxt0 : 0 ≤ ((t : ℝ)) - x := by linarith
    have hvel := abs_le.mp hGabs
    simp only []
    rw [Real.coe_toNNReal x hx0]
    nlinarith [mul_le_mul_of_nonneg_left hvel.2 hxt0, mul_le_mul_of_nonneg_left hvel.1 hxt0]
  exact maxScore_le_of hJne hΘne hwR

lemma maxScore_cut_continuousOn_of_ringfree (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (u ν : ℝ) {J : Finset ℤ} {Θ : Finset ℝ} (hJne : J.Nonempty) (hΘne : Θ.Nonempty)
    (ω : S) (hgood : good (N ω)) (he : exactDepth (N ω)) (hreg : regular (N ω))
    {s t : Time} {a b : ℝ} (ha0 : 0 ≤ a) (hbT : b ≤ (t : ℝ)) (hts : t ≤ s)
    (hno : ∀ r ∈ ringTimesSet (N ω) s J, ¬ (a < r ∧ r ≤ b))
    {G : ℝ} (hG0 : 0 ≤ G) (hG : ∀ θ ∈ Θ, |velocity P N (marks ∘ B) u + ν * θ| ≤ G) :
    ContinuousOn (fun x : ℝ => maxScore P N B read u ν J Θ t x ω) (Icc a b) := by
  rw [Metric.continuousOn_iff]
  intro x0 hx0 ε hε
  have hG1 : (0 : ℝ) < G + 1 := by linarith
  refine ⟨ε / (G + 1), div_pos hε hG1, ?_⟩
  intro x hx hxd
  rw [Real.dist_eq] at hxd ⊢
  have hdiff : ∀ w1 w2 : ℝ, w1 ∈ Icc a b → w2 ∈ Icc a b → w1 ≤ w2 →
      |maxScore P N B read u ν J Θ t w2 ω - maxScore P N B read u ν J Θ t w1 ω| ≤ (w2 - w1) * G := by
    intro w1 w2 hw1 hw2 hw12
    have hw10 : (0 : ℝ) ≤ w1 := le_trans ha0 hw1.1
    have hw2t : w2 ≤ (t : ℝ) := le_trans hw2.2 hbT
    have hno_uv : ∀ r ∈ ringTimesSet (N ω) s J, ¬ (w1 < r ∧ r ≤ w2) := by
      intro r hr hru
      apply hno r hr
      exact ⟨lt_of_le_of_lt hw1.1 hru.1, le_trans hru.2 hw2.2⟩
    exact abs_maxScore_cut_diff_le (P := P) (N := N) (B := B) (read := read) hread_eq u ν hJne hΘne
      ω hgood he hreg hw10 hw12 hw2t hts hno_uv hG
  have habs : |maxScore P N B read u ν J Θ t x ω - maxScore P N B read u ν J Θ t x0 ω| ≤
      |x - x0| * G := by
    rcases le_total x x0 with hle | hle
    · have h1 := hdiff x x0 hx hx0 hle
      calc |maxScore P N B read u ν J Θ t x ω - maxScore P N B read u ν J Θ t x0 ω|
          = |maxScore P N B read u ν J Θ t x0 ω - maxScore P N B read u ν J Θ t x ω| := abs_sub_comm _ _
        _ ≤ (x0 - x) * G := h1
        _ = |x - x0| * G := by rw [abs_of_nonpos (sub_nonpos.mpr hle)]; ring
    · have h1 := hdiff x0 x hx0 hx hle
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact h1
  have hmul : |x - x0| * G ≤ (ε / (G + 1)) * G := mul_le_mul_of_nonneg_right (le_of_lt hxd) hG0
  have hlt : (ε / (G + 1)) * G < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hG1]
    nlinarith
  linarith [habs, hmul, hlt]

lemma maxScore_at_le_of_right_vals_le (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (u ν : ℝ) {J : Finset ℤ} {Θ : Finset ℝ} (hJne : J.Nonempty) (hΘne : Θ.Nonempty)
    (ω : S) (hgood : good (N ω)) (he : exactDepth (N ω)) (hreg : regular (N ω))
    {t : Time} {x0 R G : ℝ} (hx0 : 0 ≤ x0) (hxt : x0 ≤ (t : ℝ)) (hR0 : 0 ≤ R)
    (hG0 : 0 ≤ G) (hG : ∀ θ ∈ Θ, |velocity P N (marks ∘ B) u + ν * θ| ≤ G)
    (hvals : ∀ u' : ℝ, x0 < u' → u' ≤ (t : ℝ) → maxScore P N B read u ν J Θ t u' ω ≤ R) :
    maxScore P N B read u ν J Θ t x0 ω ≤ R := by
  by_cases hxeq : x0 = (t : ℝ)
  · subst x0
    have h0 := maxScore_le_of_left_ringfree (P := P) (N := N) (B := B) (read := read) hread_eq u ν hJne hΘne
      ω hgood he (s := t) (t := t) (a := (t : ℝ)) (x := (t : ℝ)) hx0 (le_refl _) (le_refl _) (le_refl _)
      (by intro r hr hru; linarith [hru.1, hru.2]) hG
    have : (((t : ℝ)) - (t : ℝ)) * G = 0 := by ring
    rw [this] at h0
    linarith
  · have hxlt : x0 < (t : ℝ) := lt_of_le_of_ne hxt hxeq
    obtain ⟨b, hb_gt, hb_le_t, hgap⟩ := exists_gap_above (n := N ω) (t := t) (J := J) hreg hxlt
    by_contra hle
    have hRpos : (0 : ℝ) < maxScore P N B read u ν J Θ t x0 ω - R := by linarith
    set δ := min ((b - x0) / 4) ((maxScore P N B read u ν J Θ t x0 ω - R) / (2 * (G + 1))) with hδ_def
    have hδpos : 0 < δ := by
      rw [hδ_def]
      apply lt_min
      · linarith
      · apply div_pos hRpos
        linarith
    have hδ1 : δ ≤ (b - x0) / 4 := by rw [hδ_def]; exact min_le_left _ _
    have hδ2 : δ ≤ (maxScore P N B read u ν J Θ t x0 ω - R) / (2 * (G + 1)) := by rw [hδ_def]; exact min_le_right _ _
    have hx0u : x0 < x0 + δ := by linarith
    have hno_u : ∀ r ∈ ringTimesSet (N ω) t J, ¬ (x0 < r ∧ r ≤ x0 + δ) := by
      intro r hr hru
      apply hgap r hr
      constructor
      · exact hru.1
      · linarith [hru.2, hδ1]
    have hu_le_t : x0 + δ ≤ (t : ℝ) := by linarith [hδ1]
    have hL := abs_maxScore_cut_diff_le (P := P) (N := N) (B := B) (read := read) hread_eq u ν hJne hΘne
      ω hgood he hreg hx0 (le_of_lt hx0u) hu_le_t (le_refl t) hno_u hG
    have hu_val : maxScore P N B read u ν J Θ t (x0 + δ) ω ≤ R := hvals (x0 + δ) hx0u hu_le_t
    rw [abs_le] at hL
    have hmul : δ * G ≤ (maxScore P N B read u ν J Θ t x0 ω - R) / 2 := by
      have h1 : δ * G ≤ ((maxScore P N B read u ν J Θ t x0 ω - R) / (2 * (G + 1))) * G :=
        mul_le_mul_of_nonneg_right hδ2 hG0
      have hden : (0 : ℝ) < 2 * (G + 1) := by linarith
      have h2 : ((maxScore P N B read u ν J Θ t x0 ω - R) / (2 * (G + 1))) * G ≤
          (maxScore P N B read u ν J Θ t x0 ω - R) / 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hden]
        nlinarith [hRpos]
      linarith
    linarith [hL.1, hu_val]

end Scores
end AffineTails
end TetrominoDeposition.Speed
