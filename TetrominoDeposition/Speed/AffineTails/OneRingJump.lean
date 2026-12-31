/-
Le Chen. Unit (iii) AffineTails: model-independent jump bound for window
scores when the window left cut moves across an interval containing at most
one ring time on a finite anchor set. Step times of a `Route` are pairwise
distinct (`ts.Nodup`), so a strip with at most one ring time supports a strip
route with at most one step; `StepBounds` bounds that step's weight by `4` and
its site change by `4`. Used for overshoot at first-passage stops and window
comparisons across shrinking intervals.
-/
module

public import TetrominoDeposition.Speed.AffineTails.StopWinBasic
public import TetrominoDeposition.Speed.AffineTails.MonoPiece
public import TetrominoDeposition.Cell.JoinRoute
public import TetrominoDeposition.Cell.CutRoute
public import TetrominoDeposition.Graphical.Cover

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

universe v

lemma route_step_times {n : Counts} {b : Marks} {s X W cs Y Q}
    (h : Route n b s X W cs Y Q) :
    ∀ (t_win Ub : Time) (m : ℕ), (∀ v ∈ W, s < v ∧ v ≤ t_win ∧ v < Ub) → cs.length ≤ m →
      ∃ ts : List Time, ts.length = cs.length ∧ ts.Nodup ∧
        (∀ t ∈ ts, (s < t ∧ t ≤ t_win) ∧ t < Ub ∧ ∃ a : ℤ, ring n a t ∧ |a - X| ≤ 4 * (m : ℤ) + 4) := by
  induction h with
  | stop no => intro t_win Ub m hW hm; exact ⟨[], rfl, by simp, by simp⟩
  | @step x w u a g c rest y z hu fire hit last read tail ih =>
      intro t_win Ub m hW hm
      have huW := hW u hu
      have hm1 : 1 ≤ m := by
        simp only [List.length_cons] at hm
        omega
      have hrestm : rest.length ≤ m - 1 := by
        simp only [List.length_cons] at hm
        omega
      have hWtail : ∀ v ∈ Ioo s u, s < v ∧ v ≤ t_win ∧ v < u := by
        intro v hv
        exact ⟨hv.1, le_trans (le_of_lt hv.2) huW.2.1, hv.2⟩
      have hstepdist : |(a + c) - x| ≤ 4 := by
        have hsb := (step_bounds g (x - a) hit).2.2 c read
        have h1 := hsb.1
        rw [abs_le] at h1 ⊢
        omega
      have hcastm : ((m - 1 : ℕ) : ℤ) + 1 = (m : ℤ) := by
        exact_mod_cast Nat.sub_add_cancel hm1
      obtain ⟨ts_tail, hlen_t, hnod_t, hprop_t⟩ :=
        ih t_win u (m - 1) hWtail hrestm
      refine ⟨u :: ts_tail, ?_, ?_, ?_⟩
      · simp only [List.length_cons, hlen_t]
      · rw [List.nodup_cons]
        exact ⟨fun humem => lt_irrefl u (hprop_t u humem).2.1, hnod_t⟩
      · intro t ht
        rcases List.mem_cons.mp ht with hteq | htmem
        · subst t
          refine ⟨⟨huW.1, huW.2.1⟩, huW.2.2, a, fire.1, ?_⟩
          have hax : |x - a| ≤ 3 := by
            have hf := Finset.mem_Icc.mp (footprint_range g (x - a) hit)
            rw [abs_le]
            omega
          rw [abs_le] at hax ⊢
          have hm0 : (0 : ℤ) ≤ (m : ℤ) := by positivity
          constructor <;> omega
        · obtain ⟨⟨ht1, htle⟩, htlu, a', hring, hanc⟩ := hprop_t t htmem
          refine ⟨⟨ht1, htle⟩, lt_trans htlu huW.2.2, a', hring, ?_⟩
          have htri : |a' - x| ≤ |a' - (a + c)| + |(a + c) - x| := by
            have he : a' - x = (a' - (a + c)) + ((a + c) - x) := by ring
            rw [he]
            exact abs_add_le _ _
          have hm0 : (0 : ℤ) ≤ ((m - 1 : ℕ) : ℤ) := by positivity
          nlinarith [hanc, hstepdist, hcastm]

lemma route_nil_eq {n : Counts} {b : Marks} {s X W Y Q} (h : Route n b s X W [] Y Q) :
    Y = X ∧ Q = 0 := by
  cases h with
  | stop => exact ⟨rfl, rfl⟩

lemma route_short_bounds {n : Counts} {b : Marks} {s X W cs Y Q}
    (h : Route n b s X W cs Y Q) (hlen : cs.length ≤ 1) :
    |Q| ≤ 4 ∧ |Y - X| ≤ 4 := by
  cases h with
  | stop => simp
  | @step x w u a g c rest y z hu fire hit last read tail =>
      cases rest with
      | cons d ds => simp at hlen
      | nil =>
        obtain ⟨hzy, hzq⟩ := route_nil_eq tail
        have hw := (step_bounds g (X - a) hit).2.2 c read
        rw [abs_le] at hw
        rw [hzq, hzy, add_zero, abs_le, abs_le]
        constructor <;> omega

lemma route_site_disp_le {n : Counts} {b : Marks} {s X W cs Y Q}
    (h : Route n b s X W cs Y Q) : |(Y : ℤ) - X| ≤ 4 * (cs.length : ℤ) := by
  induction h with
  | stop => simp
  | @step x w u a g c rest y z hu fire hit last read tail ih =>
      have hstepdist : |(a + c) - x| ≤ 4 := by
        have hsb := (step_bounds g (x - a) hit).2.2 c read
        have h1 := hsb.1
        rw [abs_le] at h1 ⊢
        omega
      have hlen : ((c :: rest).length : ℤ) = (rest.length : ℤ) + 1 := by
        simp
      have htri : |y - x| ≤ |y - (a + c)| + |(a + c) - x| := by
        have he : y - x = (y - (a + c)) + ((a + c) - x) := by ring
        rw [he]
        exact abs_add_le _ _
      rw [hlen]
      nlinarith [ih, hstepdist, htri]

/-- Wide finite anchor set around `J` covering route sub-anchors for budget `m`. -/
def wideAnchors (n : Counts) (t : Time) (J : Finset ℤ) : Finset ℤ :=
  J.biUnion (fun y => Finset.Icc (y - (8 * (scoreDepth n y (initialWindow t) .output : ℤ) + 32))
    (y + (8 * (scoreDepth n y (initialWindow t) .output : ℤ) + 32)))

lemma wideAnchors_mem {n : Counts} {t : Time} {J : Finset ℤ} {y a : ℤ}
    (hy : y ∈ J) (ha : |a - y| ≤ 8 * (scoreDepth n y (initialWindow t) .output : ℤ) + 32) :
    a ∈ wideAnchors n t J := by
  rw [wideAnchors, Finset.mem_biUnion]
  refine ⟨y, hy, ?_⟩
  rw [Finset.mem_Icc]
  rw [abs_le] at ha
  omega

/-- Real times up to `t` of rings on anchors in `A`. -/
def ringTimesOn (n : Counts) (t : Time) (A : Finset ℤ) : Set ℝ :=
  (fun tv : Time => (tv : ℝ)) '' {tv : Time | tv ≤ t ∧ ∃ a₀ ∈ A, ring n a₀ tv}

lemma ringTimesOn_finite {n : Counts} (hreg : regular n) (t : Time) (A : Finset ℤ) :
    (ringTimesOn n t A).Finite := by
  have hsub : {tv : Time | tv ≤ t ∧ ∃ a₀ ∈ A, ring n a₀ tv} ⊆
      ⋃ a₀ ∈ (A : Set ℤ), {tv : Time | tv ≤ t ∧ ring n a₀ tv} := by
    intro tv htv
    obtain ⟨htle, a₀, haA, hring⟩ := htv
    exact Set.mem_biUnion haA ⟨htle, hring⟩
  have hfin : {tv : Time | tv ≤ t ∧ ∃ a₀ ∈ A, ring n a₀ tv}.Finite := by
    apply Set.Finite.subset _ hsub
    exact Set.Finite.biUnion A.finite_toSet (fun a₀ _ => (hreg a₀).2.2.2.1 t)
  exact hfin.image (fun tv : Time => (tv : ℝ))

/-- Strip route length bound: at most one ring time on `ringTimesOn` in the real
interval `(c1, c2]` implies strip route list length at most one. -/
lemma strip_route_len_le_one {n : Counts} {b : Marks} (_he : exactDepth n)
    {c1 c2 t S_hor : Time} (hc2t : c2 ≤ t) (htS : t ≤ S_hor)
    {J : Finset ℤ} {y0 X_s Y_s Q_s : ℤ} {e : List ℤ} (m : ℕ)
    (hy0 : y0 ∈ J) (hm : e.length ≤ m) (hm_def : m ≤ scoreDepth n y0 (initialWindow t) .output)
    (hD : |X_s - y0| ≤ 4 * (m : ℤ) + 4)
    (hstrip : Route n b c1 X_s (Ioc c1 c2) e Y_s Q_s)
    (honly : ∀ r₁ ∈ ringTimesOn n S_hor (wideAnchors n t J),
      ∀ r₂ ∈ ringTimesOn n S_hor (wideAnchors n t J),
        r₁ ∈ Ioc (c1 : ℝ) (c2 : ℝ) → r₂ ∈ Ioc (c1 : ℝ) (c2 : ℝ) → r₁ = r₂) :
    e.length ≤ 1 := by
  obtain ⟨Ub, hUbgt⟩ := exists_gt c2
  have hW : ∀ v ∈ Ioc c1 c2, c1 < v ∧ v ≤ c2 ∧ v < Ub := by
    intro v hv
    exact ⟨hv.1, hv.2, lt_of_le_of_lt hv.2 hUbgt⟩
  obtain ⟨ts, htslen, htsnod, htsprop⟩ := route_step_times hstrip c2 Ub m hW hm
  have hmem_all : ∀ t' ∈ ts, ((t' : ℝ) ∈ ringTimesOn n S_hor (wideAnchors n t J)) ∧
      ((t' : ℝ) ∈ Ioc (c1 : ℝ) (c2 : ℝ)) := by
    intro t' ht'
    obtain ⟨⟨ht1, htle⟩, htlu, a₀, hring, hanc⟩ := htsprop t' ht'
    have htc2 : t' ≤ c2 := htle
    have htc2R : (t' : ℝ) ≤ ((c2 : Time) : ℝ) := by exact_mod_cast htc2
    have htS_mem : t' ≤ S_hor := le_trans htc2 (le_trans hc2t htS)
    have hA : a₀ ∈ wideAnchors n t J := by
      have hm_le_sd : (m : ℤ) ≤ (scoreDepth n y0 (initialWindow t) .output : ℤ) := by exact_mod_cast hm_def
      apply wideAnchors_mem hy0
      have htri : |a₀ - y0| ≤ |a₀ - X_s| + |X_s - y0| := by
        have he : a₀ - y0 = (a₀ - X_s) + (X_s - y0) := by ring
        rw [he]
        exact abs_add_le _ _
      omega
    have hmem_set : (t' : ℝ) ∈ ringTimesOn n S_hor (wideAnchors n t J) :=
      ⟨t', ⟨htS_mem, a₀, hA, hring⟩, rfl⟩
    have h1 : ((c1 : Time) : ℝ) < (t' : ℝ) := by exact_mod_cast ht1
    exact ⟨hmem_set, ⟨h1, htc2R⟩⟩
  cases ts with
  | nil => simp at htslen; omega
  | cons a tl =>
      cases tl with
      | nil => simp at htslen; omega
      | cons b tl2 =>
        have ha := hmem_all a (by simp)
        have hb := hmem_all b (by simp)
        have habR : ((a : ℝ)) = ((b : ℝ)) := honly (a : ℝ) ha.1 (b : ℝ) hb.1 ha.2 hb.2
        have hab : a = b := by exact_mod_cast habR
        subst hab
        have hnod := htsnod
        rw [List.nodup_cons] at hnod
        exact (hnod.1 (by simp)).elim

/-- Left-cut `lineScore` jump across an interval with at most one ring time:
for `c1 ≤ c2` the wider window `(c1, t]` exceeds the narrower window `(c2, t]`
by at most `4 + 4*|u_s|`. -/
lemma lineScore_jump_left_le {n : Counts} {b : Marks} (hn : good n) (he : exactDepth n)
    {c1 c2 t S_hor : Time} (hc12 : c1 ≤ c2) (hc2t : c2 ≤ t) (htS : t ≤ S_hor)
    {J : Finset ℤ} {y : ℤ} (hyJ : y ∈ J) {u_s : ℝ}
    (honly : ∀ r₁ ∈ ringTimesOn n S_hor (wideAnchors n t J),
      ∀ r₂ ∈ ringTimesOn n S_hor (wideAnchors n t J),
        r₁ ∈ Ioc (c1 : ℝ) (c2 : ℝ) → r₂ ∈ Ioc (c1 : ℝ) (c2 : ℝ) → r₁ = r₂) :
    lineScore n b y (wCT c1 t) .output u_s - lineScore n b y (wCT c2 t) .output u_s ≤
      4 + 4 * |u_s| := by
  have hc1t : c1 ≤ t := le_trans hc12 hc2t
  have hw1 : wCT c1 t = (⟨(c1, t), hc1t⟩ : Window) := wCT_eq hc1t
  have hw2 : wCT c2 t = (⟨(c2, t), hc2t⟩ : Window) := wCT_eq hc2t
  rw [hw1, hw2]
  have hmax := score_is_max (b := b) (z := y) (w := (⟨(c1, t), hc1t⟩ : Window)) (side := .output) (u := u_s) hn he
  obtain ⟨⟨i, q⟩, hmem, heq⟩ := hmax.1
  simp only [choices, Set.mem_ofPred_eq, EndFixed.start, EndFixed.finish] at hmem
  have hline1 : lineScore n b y (⟨(c1, t), hc1t⟩ : Window) .output u_s = (q : ℝ) + u_s * (i : ℝ) := by
    rw [← pay_output_sub u_s i q]
    exact heq.symm
  have hpass1 : passage n b c1 t (y + i) y = (↑q : WithBot ℤ) := hmem
  have hq_mem : q ∈ weightsAt n b c1 t (y + i) y := ((passage_coe hn hc1t).mp hpass1).1
  obtain ⟨cs, hcs⟩ := hq_mem
  obtain ⟨z_mid, l, e, a_e, d_l, hl, he_r, hcs_eq, hq_eq⟩ := cut_route hc12 hc2t hcs
  have hcs_len : cs.length ≤ scoreDepth n y (initialWindow t) .output :=
    route_len_le_scoreDepth he hcs
  have hl_len : l.length ≤ scoreDepth n y (initialWindow t) .output := by
    rw [hcs_eq, List.length_append] at hcs_len
    omega
  have he_len : e.length ≤ scoreDepth n y (initialWindow t) .output := by
    rw [hcs_eq, List.length_append] at hcs_len
    omega
  have hdisp_l : |z_mid - y| ≤ 4 * (l.length : ℤ) := route_site_disp_le hl
  have hDz : |z_mid - y| ≤ 4 * (scoreDepth n y (initialWindow t) .output : ℤ) + 4 := by
    have hlR : (l.length : ℤ) ≤ (scoreDepth n y (initialWindow t) .output : ℤ) := by exact_mod_cast hl_len
    omega
  have hlen_e := strip_route_len_le_one he hc2t htS (scoreDepth n y (initialWindow t) .output)
    hyJ he_len (le_refl _) hDz he_r honly
  obtain ⟨ha4, hdis4⟩ := route_short_bounds he_r hlen_e
  have ha_le : a_e ≤ 4 := (abs_le.mp ha4).2
  have hd_mem : d_l ∈ weightsAt n b c2 t z_mid y :=
    show ∃ cs', Route n b c2 y (Ioc c2 t) cs' z_mid d_l from ⟨l, hl⟩
  have hne : passage n b c2 t z_mid y ≠ (⊥ : WithBot ℤ) := by
    intro hb
    have h0 := passage_bot.mp hb
    rw [h0] at hd_mem
    simp at hd_mem
  obtain ⟨q2', hq2'_eq, hq2'_mem⟩ := optimal_weight hn hc2t hne
  have hd_le : d_l ≤ q2' := ((passage_coe hn hc2t).mp hq2'_eq).2 hd_mem
  have hq_int : q ≤ 4 + q2' := by omega
  have hqR : (q : ℝ) ≤ 4 + (q2' : ℝ) := by exact_mod_cast hq_int
  have hDreal : |(i : ℝ) - (((z_mid : ℝ)) - (y : ℝ))| ≤ 4 := by
    have hEq : (i : ℝ) - (((z_mid : ℝ)) - (y : ℝ)) = (((y + i : ℤ) : ℝ)) - ((z_mid : ℝ)) := by
      push_cast
      ring
    rw [hEq]
    exact_mod_cast hdis4
  have hpay2 := pay_mem_lineScore_le (w := (⟨(c2, t), hc2t⟩ : Window)) hn he (u := u_s) (x := z_mid) (q := q2') hq2'_eq
  have hdu_dI : u_s * ((i : ℝ) - (((z_mid : ℝ)) - (y : ℝ))) ≤ 4 * |u_s| := by
    calc u_s * ((i : ℝ) - (((z_mid : ℝ)) - (y : ℝ)))
        ≤ |u_s * ((i : ℝ) - (((z_mid : ℝ)) - (y : ℝ)))| := le_abs_self _
      _ = |u_s| * |(i : ℝ) - (((z_mid : ℝ)) - (y : ℝ))| := abs_mul _ _
      _ ≤ |u_s| * 4 := mul_le_mul_of_nonneg_left hDreal (abs_nonneg u_s)
      _ = 4 * |u_s| := by ring
  have hline2 : (q2' : ℝ) + u_s * (((z_mid : ℝ)) - (y : ℝ)) ≤ lineScore n b y (⟨(c2, t), hc2t⟩ : Window) .output u_s := hpay2
  linarith [hline1, hqR, hline2, hdu_dI]


section JumpScores
variable {S : Type v} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
  {N : S → Counts} {B : S → Bits} {read : Counts × Marks → ScoreField}

lemma four_add_le_jumpAllow {u h θ : ℝ} (hh : 0 < h) (hθ : θ ∈ slopes2 h) :
    4 + 4 * |u + θ| ≤ 4 + 4 * (|u| + h) := by
  rw [mem_slopes2] at hθ
  have htabs : |θ| ≤ h := by
    rcases hθ with h1 | h1 <;> rw [h1] <;> simp [abs_of_pos hh]
  have habs : |u + θ| ≤ |u| + h := by
    calc |u + θ| ≤ |u| + |θ| := abs_add_le _ _
      _ ≤ |u| + h := by linarith
  nlinarith

lemma wScoreR_jump_left_le (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (u ν θ : ℝ) {J : Finset ℤ} {y : ℤ} (hyJ : y ∈ J)
    {t S_hor : Time} {x1 x2 : ℝ} (htS : t ≤ S_hor)
    (ω : S) (hgood : good (N ω)) (he : exactDepth (N ω))
    (hx10 : 0 ≤ x1) (hx12 : x1 ≤ x2) (hx2t : x2 ≤ (t : ℝ))
    (honly : ∀ r₁ ∈ ringTimesOn (N ω) S_hor (wideAnchors (N ω) t J),
      ∀ r₂ ∈ ringTimesOn (N ω) S_hor (wideAnchors (N ω) t J),
        r₁ ∈ Ioc x1 x2 → r₂ ∈ Ioc x1 x2 → r₁ = r₂) :
    wScoreR P N B read u ν θ y (wCT (Real.toNNReal x1) t) ω -
      wScoreR P N B read u ν θ y (wCT (Real.toNNReal x2) t) ω ≤
        (4 + 4 * |u + θ|) + (x1 - x2) * (velocity P N (marks ∘ B) u + ν * θ) := by
  have hx20 : (0 : ℝ) ≤ x2 := le_trans hx10 hx12
  have hc12 : Real.toNNReal x1 ≤ Real.toNNReal x2 := by
    apply (NNReal.coe_le_coe).mp
    rw [Real.coe_toNNReal x1 hx10, Real.coe_toNNReal x2 hx20]
    exact hx12
  have hc2t : Real.toNNReal x2 ≤ t := by
    apply (NNReal.coe_le_coe).mp
    rw [Real.coe_toNNReal x2 hx20]
    exact hx2t
  have hc1t : Real.toNNReal x1 ≤ t := le_trans hc12 hc2t
  have honly' : ∀ r₁ ∈ ringTimesOn (N ω) S_hor (wideAnchors (N ω) t J),
      ∀ r₂ ∈ ringTimesOn (N ω) S_hor (wideAnchors (N ω) t J),
        r₁ ∈ Ioc ((Real.toNNReal x1 : Time) : ℝ) ((Real.toNNReal x2 : Time) : ℝ) →
        r₂ ∈ Ioc ((Real.toNNReal x1 : Time) : ℝ) ((Real.toNNReal x2 : Time) : ℝ) → r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂ h1 h2
    rw [Real.coe_toNNReal x1 hx10, Real.coe_toNNReal x2 hx20] at h1 h2
    exact honly r₁ hr₁ r₂ hr₂ h1 h2
  have hls := lineScore_jump_left_le (n := N ω) (b := marks (B ω)) hgood he hc12 hc2t htS hyJ (u_s := u + θ) honly'
  have hmono := lineScore_mono_window (n := N ω) (b := marks (B ω)) (y := y)
    (s := Real.toNNReal x2) (t := t) (s' := Real.toNNReal x1) (t' := t) (u := u + θ) hgood he hc2t hc12 (le_refl t)
  have hwc1 : wCT (Real.toNNReal x1) t = (⟨(Real.toNNReal x1, t), hc1t⟩ : Window) := wCT_eq hc1t
  have hwc2 : wCT (Real.toNNReal x2) t = (⟨(Real.toNNReal x2, t), hc2t⟩ : Window) := wCT_eq hc2t
  rw [← hwc1, ← hwc2] at hmono
  have habs_ls : |lineScore (N ω) (marks (B ω)) y (wCT (Real.toNNReal x1) t) .output (u + θ) -
      lineScore (N ω) (marks (B ω)) y (wCT (Real.toNNReal x2) t) .output (u + θ)| ≤
      (4 + 4 * |u + θ|) := by
    rw [abs_le]
    constructor <;> linarith
  have e1 := wCT_coe_of_le (t := t) hx10 (le_trans hx12 hx2t)
  have e2 := wCT_coe_of_le (t := t) hx20 hx2t
  rw [wScoreR_eq_lScoreR_sub, wScoreR_eq_lScoreR_sub,
    lScoreR_eq_lineScore hread_eq u ν θ y _ ω hgood he,
    lScoreR_eq_lineScore hread_eq u ν θ y _ ω hgood he]
  rw [e1, e2]
  simp only []
  rw [Real.coe_toNNReal x1 hx10, Real.coe_toNNReal x2 hx20]
  have hexp :
      ((lineScore (N ω) (marks (B ω)) y (wCT (Real.toNNReal x1) t) .output (u + θ) -
        (((t : ℝ)) - x1) * (velocity P N (marks ∘ B) u + ν * θ)) -
      (lineScore (N ω) (marks (B ω)) y (wCT (Real.toNNReal x2) t) .output (u + θ) -
        (((t : ℝ)) - x2) * (velocity P N (marks ∘ B) u + ν * θ))) =
      (lineScore (N ω) (marks (B ω)) y (wCT (Real.toNNReal x1) t) .output (u + θ) -
        lineScore (N ω) (marks (B ω)) y (wCT (Real.toNNReal x2) t) .output (u + θ)) +
      (x1 - x2) * (velocity P N (marks ∘ B) u + ν * θ) := by ring
  rw [hexp]
  have hle_ls := (abs_le.mp habs_ls).2
  linarith

lemma maxScore_jump_left_le (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (u ν : ℝ) {J : Finset ℤ} {Θ : Finset ℝ} (hJne : J.Nonempty) (hΘne : Θ.Nonempty)
    {t S_hor : Time} {x1 x2 J₀ G : ℝ} (htS : t ≤ S_hor) (_hJ₀ : 0 ≤ J₀)
    (hJ₀b : ∀ θ ∈ Θ, 4 + 4 * |u + θ| ≤ J₀) (_hG0 : 0 ≤ G)
    (hG : ∀ θ ∈ Θ, |velocity P N (marks ∘ B) u + ν * θ| ≤ G)
    (ω : S) (hgood : good (N ω)) (he : exactDepth (N ω))
    (hx10 : 0 ≤ x1) (hx12 : x1 ≤ x2) (hx2t : x2 ≤ (t : ℝ))
    (honly : ∀ r₁ ∈ ringTimesOn (N ω) S_hor (wideAnchors (N ω) t J),
      ∀ r₂ ∈ ringTimesOn (N ω) S_hor (wideAnchors (N ω) t J),
        r₁ ∈ Ioc x1 x2 → r₂ ∈ Ioc x1 x2 → r₁ = r₂) :
    maxScore P N B read u ν J Θ t x1 ω ≤
      maxScore P N B read u ν J Θ t x2 ω + (J₀ + (x2 - x1) * G) := by
  have hx20 : (0 : ℝ) ≤ x2 := le_trans hx10 hx12
  have hx12non : (0 : ℝ) ≤ x2 - x1 := by linarith
  apply maxScore_le_of hJne hΘne
  intro y hy θ hθ
  have hw := wScoreR_jump_left_le (P := P) (N := N) (B := B) (read := read) hread_eq u ν θ hy htS ω hgood he
    hx10 hx12 hx2t honly
  have hl2 : wScoreR P N B read u ν θ y (wCT (Real.toNNReal x2) t) ω ≤
      maxScore P N B read u ν J Θ t x2 ω := le_maxScore hy hθ
  have hJθ := hJ₀b θ hθ
  have hv := hG θ hθ
  have hv_ge : -G ≤ velocity P N (marks ∘ B) u + ν * θ := (abs_le.mp hv).1
  have hmul : (x1 - x2) * (velocity P N (marks ∘ B) u + ν * θ) ≤ (x2 - x1) * G := by
    have hm := mul_le_mul_of_nonneg_left hv_ge hx12non
    nlinarith
  linarith

end JumpScores
end AffineTails
end TetrominoDeposition.Speed
