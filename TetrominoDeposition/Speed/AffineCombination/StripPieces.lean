/-
Le Chen. Unit A3 AffineCombination: cutting a strip route into `k` pieces of
sticky duration `T`, pigeonhole selection of one piece with average reward,
and local strip position bounds for decompositions of that piece. Uses
`cut_route`, `join_route`, `best_weight`, `optimal_weight` from prebuilt `Cell`
modules.
-/

module

public import TetrominoDeposition.Speed.AffineCombination.ScaleD
public import TetrominoDeposition.Cell.CutRoute
public import TetrominoDeposition.Cell.JoinRoute
public import TetrominoDeposition.Cell.Stay
public import TetrominoDeposition.Cell.PassageValue
public import TetrominoDeposition.Ages.SlabCut

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open TetrominoDeposition.Graphical TetrominoDeposition.Cell
open TetrominoDeposition.Ages

namespace TetrominoDeposition.Speed
namespace Rays
namespace A3

lemma physical_mono_r {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω) :
    Monotone X.physical := by
  intro a b hab
  exact Real.toNNReal_mono (div_le_div_of_nonneg_right hab X.pos.le)

lemma physical_zero_a3 {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω) :
    X.physical 0 = 0 := by
  simp [Diagram.physical]

lemma hasScore_of_passage_phys {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
    (u : ℝ) {a p : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) {x y k : ℤ}
    (hpass : passage (X.N ω) (marks (X.B ω)) (X.physical a) (X.physical (a + p)) x y =
      (↑k : WithBot ℤ)) :
    X.HasScore a p u x y ω (X.d * (k : ℝ) - X.drift * p + u * ((x : ℝ) - y)) := by
  have hs1 : (X.slab a p).val.1 = X.physical a := X.slab_start a p
  have hs2 : (X.slab a p).val.2 = X.physical (a + p) := X.slab_finish ha hp
  refine ⟨k, ?_, rfl⟩
  rw [hs1, hs2]
  exact hpass

lemma route_split_cuts {n : Counts} {b : Marks} {cuts : ℕ → Time} (hcuts : Monotone cuts)
    (k : ℕ) :
    ∀ {cs : List ℤ} {x y q : ℤ},
    Route n b (cuts 0) y (Ioc (cuts 0) (cuts k)) cs x q →
    ∃ (pos wts : ℕ → ℤ) (lists : ℕ → List ℤ),
      pos 0 = x ∧ pos k = y ∧ (∑ j ∈ Finset.range k, wts j) = q ∧
      (∀ j, j < k →
        Route n b (cuts j) (pos (j + 1)) (Ioc (cuts j) (cuts (j + 1))) (lists j) (pos j) (wts j)) ∧
      (∀ j, j < k → ∃ (pre_l suf_l : List ℤ) (a_pre a_suf : ℤ),
        Route n b (cuts 0) (pos j) (Ioc (cuts 0) (cuts j)) pre_l (pos 0) a_pre ∧
        Route n b (cuts (j + 1)) (pos k) (Ioc (cuts (j + 1)) (cuts k)) suf_l (pos (j + 1)) a_suf ∧
        cs = suf_l ++ (lists j ++ pre_l) ∧ q = a_pre + (wts j + a_suf)) := by
  induction k with
  | zero =>
    intro cs x y q h
    obtain ⟨hxy, hq0⟩ := route_same_time h
    refine ⟨fun _ => x, fun _ => 0, fun _ => [], rfl, hxy, by simp [hq0], ?_, ?_⟩
    · intro j hj; omega
    · intro j hj; omega
  | succ k ih =>
    intro cs x y q h
    have h01 : cuts 0 ≤ cuts k := hcuts (Nat.zero_le k)
    have h12 : cuts k ≤ cuts (k + 1) := hcuts (by omega)
    obtain ⟨z, l_suf, e_pre, a_pre_all, d_suf, hl, he, hcat, hq⟩ := cut_route h01 h12 h
    obtain ⟨pos, wts, lists, hp0, hpk, hsum, hpieces, houter⟩ := ih he
    have hposk : pos k = z := hpk
    have hpos0 : pos 0 = x := hp0
    let pos' : ℕ → ℤ := fun i => if i ≤ k then pos i else y
    let wts' : ℕ → ℤ := fun i => if i < k then wts i else d_suf
    let lists' : ℕ → List ℤ := fun i => if i < k then lists i else l_suf
    have hp'0 : pos' 0 = x := by simp [pos', hpos0]
    have hp'k : pos' k = z := by simp [pos', hposk]
    have hp'k1 : pos' (k + 1) = y := by simp [pos']
    have hsum' : (∑ j ∈ Finset.range (k + 1), wts' j) = q := by
      rw [Finset.sum_range_succ]
      have hsub : ∑ j ∈ Finset.range k, wts' j = ∑ j ∈ Finset.range k, wts j := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [wts', Finset.mem_range.mp hi]
      have hwk : wts' k = d_suf := by simp [wts']
      rw [hsub, hsum, hwk]
      omega
    refine ⟨pos', wts', lists', hp'0, hp'k1, hsum', ?_, ?_⟩
    · intro j hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjk | hjeq
      · have h1 : pos' (j + 1) = pos (j + 1) := by simp [pos', show j + 1 ≤ k by omega]
        have h0 : pos' j = pos j := by simp [pos', show j ≤ k by omega]
        have hw : wts' j = wts j := by simp [wts', hjk]
        have hlst : lists' j = lists j := by simp [lists', hjk]
        rw [h1, h0, hw, hlst]
        exact hpieces j hjk
      · subst hjeq
        have hw : wts' j = d_suf := by simp [wts']
        have hlst : lists' j = l_suf := by simp [lists']
        rw [hp'k1, hp'k, hw, hlst]
        exact hl
    · intro j hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjk | hjeq
      · obtain ⟨pre_l, suf_l, a_p, a_s, hpre, hsuf, hcs_eq, hq_eq⟩ := houter j hjk
        have hpsj : pos' j = pos j := by simp [pos', show j ≤ k by omega]
        have hpsj1 : pos' (j + 1) = pos (j + 1) := by simp [pos', show j + 1 ≤ k by omega]
        have hlsj : lists' j = lists j := by simp [lists', hjk]
        rw [hpos0] at hpre
        have hpre' : Route n b (cuts 0) (pos' j) (Ioc (cuts 0) (cuts j)) pre_l
            (pos' 0) a_p := by
          rw [hpsj, hp'0]
          exact hpre
        have hjk_le : cuts (j + 1) ≤ cuts k := hcuts (by omega)
        have hkk1 : cuts k ≤ cuts (k + 1) := hcuts (by omega)
        have hsuf_z : Route n b (cuts (j + 1)) z (Ioc (cuts (j + 1)) (cuts k))
            suf_l (pos (j + 1)) a_s := by
          rw [← hposk]
          exact hsuf
        have hjoin := join_route hjk_le hkk1 hl hsuf_z
        have hsuf' : Route n b (cuts (j + 1)) (pos' (k + 1))
            (Ioc (cuts (j + 1)) (cuts (k + 1))) (l_suf ++ suf_l) (pos' (j + 1))
            (a_s + d_suf) := by
          rw [hp'k1, hpsj1]
          exact hjoin
        refine ⟨pre_l, l_suf ++ suf_l, a_p, a_s + d_suf, hpre', hsuf', ?_, ?_⟩
        · rw [hcat, hcs_eq, hlsj]
          simp only [List.append_assoc]
        · have hwj : wts' j = wts j := by simp [wts', hjk]
          rw [hwj]
          omega
      · subst j
        refine ⟨e_pre, [], a_pre_all, 0, ?_, ?_, ?_, ?_⟩
        · rw [hp'k, hp'0]
          exact he
        · have hst : Route n b (cuts (k + 1)) (pos' (k + 1))
              (Ioc (cuts (k + 1)) (cuts (k + 1))) [] (pos' (k + 1)) 0 :=
            Route.stop (by simp)
          exact hst
        · have hlk : lists' k = l_suf := by simp [lists']
          rw [List.nil_append, hlk]
          exact hcat
        · have hwk : wts' k = d_suf := by simp [wts']
          rw [hwk, add_zero]
          exact hq

lemma optimal_of_route {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
    (hn : good (X.N ω)) {s t : Time} (hst : s ≤ t) {x y w : ℤ} {l : List ℤ}
    (hr : Route (X.N ω) (marks (X.B ω)) s y (Ioc s t) l x w) :
    ∃ kmax : ℤ, passage (X.N ω) (marks (X.B ω)) s t x y = (↑kmax : WithBot ℤ) ∧ w ≤ kmax := by
  have hqmem : w ∈ weightsAt (X.N ω) (marks (X.B ω)) s t x y := ⟨l, hr⟩
  have hne : (weightsAt (X.N ω) (marks (X.B ω)) s t x y).Nonempty := ⟨w, hqmem⟩
  have hbest := best_weight hn hst hqmem
  have hne_bot : passage (X.N ω) (marks (X.B ω)) s t x y ≠ (⊥ : WithBot ℤ) := by
    intro hb
    exact hne.ne_empty (passage_bot.mp hb)
  obtain ⟨kmax, hk_eq, _⟩ := optimal_weight hn hst hne_bot
  refine ⟨kmax, hk_eq, ?_⟩
  rw [hk_eq] at hbest
  exact WithBot.coe_le_coe.mp hbest

lemma piece_pos_bound {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
    {ν T R_in : ℝ} {p0 : ℤ} {j k : ℕ} {p_piece : ℤ}
    {xin xout y x q w_piece : ℤ} {lm cs pre_l suf_l : List ℤ} {a_pre a_suf : ℤ}
    (hj : j < k) (hT : 0 < T)
    (hpre : Route (X.N ω) (marks (X.B ω)) 0 xin (Ioc 0 (X.physical ((j : ℝ) * T))) pre_l x a_pre)
    (hsuf : Route (X.N ω) (marks (X.B ω)) (X.physical (((j + 1 : ℕ) : ℝ) * T)) y
      (Ioc (X.physical (((j + 1 : ℕ) : ℝ) * T)) (X.physical ((k : ℝ) * T))) suf_l xout a_suf)
    (hcs_eq : cs = suf_l ++ (lm ++ pre_l)) (hq_eq : q = a_pre + (w_piece + a_suf))
    (hcut : ∀ s ∈ Set.Icc 0 ((k : ℝ) * T), ∀ (z : ℤ) (later earlier : List ℤ) (a b' : ℤ),
      Route (X.N ω) (marks (X.B ω)) (X.physical s) y
        (Ioc (X.physical s) (X.physical ((k : ℝ) * T))) later z b' →
      Route (X.N ω) (marks (X.B ω)) 0 z
        (Ioc 0 (X.physical s)) earlier x a →
      cs = later ++ earlier → q = a + b' →
      |(z : ℝ) - (p0 : ℝ) - ν * ((k : ℝ) * T - s)| ≤ R_in)
    (hp_piece : |(p0 : ℝ) + ν * (((k : ℝ) * T) - (j : ℝ) * T - T) - (p_piece : ℝ)| ≤ 1) :
    ∀ (s : ℝ), 0 ≤ s → s ≤ T → ∀ (z : ℤ) (later_p earlier_p : List ℤ) (a_p b_p : ℤ),
      Route (X.N ω) (marks (X.B ω)) (X.physical ((j : ℝ) * T + s)) xout
        (Ioc (X.physical ((j : ℝ) * T + s)) (X.physical (((j + 1 : ℕ) : ℝ) * T))) later_p z b_p →
      Route (X.N ω) (marks (X.B ω)) (X.physical ((j : ℝ) * T)) z
        (Ioc (X.physical ((j : ℝ) * T)) (X.physical ((j : ℝ) * T + s))) earlier_p xin a_p →
      lm = later_p ++ earlier_p → w_piece = a_p + b_p →
      |(z : ℝ) - (p_piece : ℝ) - ν * (T - s)| ≤ R_in + 1 := by
  intro s hs0 hsT z later_p earlier_p a_p b_p hlater_p hearlier_p hcat_lm hq_lm
  have huc_le : X.physical ((j : ℝ) * T + s) ≤ X.physical (((j + 1 : ℕ) : ℝ) * T) := by
    apply physical_mono_r X
    have he : ((j + 1 : ℕ) : ℝ) * T = (j : ℝ) * T + T := by push_cast; ring
    rw [he]
    linarith only [hsT]
  have hrb_k : X.physical (((j + 1 : ℕ) : ℝ) * T) ≤ X.physical ((k : ℝ) * T) := by
    apply physical_mono_r X
    apply mul_le_mul_of_nonneg_right _ hT.le
    exact_mod_cast Nat.succ_le_of_lt hj
  have hlater_g := join_route huc_le hrb_k hsuf hlater_p
  have h0_le : (0 : Time) ≤ X.physical ((j : ℝ) * T) := bot_le
  have hcut_le : X.physical ((j : ℝ) * T) ≤ X.physical ((j : ℝ) * T + s) :=
    physical_mono_r X (by linarith only [hs0])
  have hearlier_g := join_route h0_le hcut_le hearlier_p hpre
  have hs_glob_in : (j : ℝ) * T + s ∈ Set.Icc 0 ((k : ℝ) * T) := by
    constructor
    · have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have hprod : (0 : ℝ) ≤ (j : ℝ) * T := mul_nonneg hj0 hT.le
      linarith only [hprod, hs0]
    · have hcast : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
      have hmul := mul_le_mul_of_nonneg_right hcast hT.le
      have he : ((j : ℝ) + 1) * T = (j : ℝ) * T + T := by ring
      rw [he] at hmul
      linarith only [hmul, hsT]
  have hweight : q = (a_pre + a_p) + (b_p + a_suf) := by omega
  have hcs_join : cs = (suf_l ++ later_p) ++ (earlier_p ++ pre_l) := by
    simp only [hcs_eq, hcat_lm, List.append_assoc]
  have hglobal := hcut ((j : ℝ) * T + s) hs_glob_in z (suf_l ++ later_p) (earlier_p ++ pre_l)
    (a_pre + a_p) (b_p + a_suf) hlater_g hearlier_g hcs_join hweight
  have heq : (z : ℝ) - (p_piece : ℝ) - ν * (T - s) =
      ((z : ℝ) - (p0 : ℝ) - ν * ((k : ℝ) * T - ((j : ℝ) * T + s))) +
        ((p0 : ℝ) + ν * (((k : ℝ) * T) - (j : ℝ) * T - T) - (p_piece : ℝ)) := by
    ring
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add hglobal hp_piece)

set_option maxHeartbeats 800000 in
lemma exists_good_piece {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
    (hn : good (X.N ω)) {k : ℕ} (hk : 1 ≤ k) {T : ℝ} (hT : 0 < T)
    {v ν R_in loss_in : ℝ} {p0 : ℤ}
    (hp : inStrip X v ν ((k : ℝ) * T) R_in loss_in p0 true ω) :
    ∃ (j : ℕ) (xin xout kmax p_piece : ℤ) (lm : List ℤ) (w_piece : ℤ),
      j < k ∧
      Route (X.N ω) (marks (X.B ω)) (X.physical ((j : ℝ) * T)) xout
        (Ioc (X.physical ((j : ℝ) * T)) (X.physical (((j + 1 : ℕ) : ℝ) * T))) lm xin w_piece ∧
      passage (X.N ω) (marks (X.B ω)) (X.physical ((j : ℝ) * T))
        (X.physical (((j + 1 : ℕ) : ℝ) * T)) xin xout = (↑kmax : WithBot ℤ) ∧
      (-(loss_in) / (k : ℝ) ≤
        X.d * (w_piece : ℝ) - X.drift * T + v * ((xin : ℝ) - xout) - T * X.speed v) ∧
      (∀ (s : ℝ), 0 ≤ s → s ≤ T → ∀ (z : ℤ) (later_p earlier_p : List ℤ) (a b' : ℤ),
        Route (X.N ω) (marks (X.B ω)) (X.physical ((j : ℝ) * T + s)) xout
          (Ioc (X.physical ((j : ℝ) * T + s)) (X.physical (((j + 1 : ℕ) : ℝ) * T))) later_p z b' →
        Route (X.N ω) (marks (X.B ω)) (X.physical ((j : ℝ) * T)) z
          (Ioc (X.physical ((j : ℝ) * T)) (X.physical ((j : ℝ) * T + s))) earlier_p xin a →
        lm = later_p ++ earlier_p → w_piece = a + b' →
        |(z : ℝ) - (p_piece : ℝ) - ν * (T - s)| ≤ R_in + 1) ∧
      p_piece = ⌊(p0 : ℝ) + ν * (((k : ℝ) * T) - (j : ℝ) * T - T)⌋ ∧ w_piece ≤ kmax := by
  classical
  unfold inStrip at hp
  dsimp only at hp
  obtain ⟨cs, x, y, q, hr, hwin, hrew, hpos⟩ := hp
  set cuts : ℕ → Time := fun j => X.physical ((j : ℝ) * T) with hcuts_def
  have hc0 : cuts 0 = 0 := by
    rw [hcuts_def]
    simp [physical_zero_a3]
  have hcuts_mono : Monotone cuts := by
    intro a b hab
    simp only [hcuts_def]
    apply physical_mono_r X
    apply mul_le_mul_of_nonneg_right _ hT.le
    exact_mod_cast hab
  have hr' : Route (X.N ω) (marks (X.B ω)) (cuts 0) y (Ioc (cuts 0) (cuts k)) cs x q := by
    rw [hc0]
    exact hr
  obtain ⟨pos, wts, lists, hp0, hpk, hsum, hpieces, houter⟩ :=
    route_split_cuts hcuts_mono k hr'
  let rc : ℕ → ℝ := fun j =>
    X.d * ((wts j : ℝ)) - X.drift * T + v * (((pos j : ℤ) : ℝ) - ((pos (j + 1) : ℤ) : ℝ)) -
      T * X.speed v
  have hrc_eq (j : ℕ) : rc j =
      X.d * ((wts j : ℝ)) - X.drift * T + v * (((pos j : ℤ) : ℝ) - ((pos (j + 1) : ℤ) : ℝ)) -
        T * X.speed v := rfl
  have hsum_w : ∑ j ∈ Finset.range k, ((wts j : ℝ)) = (q : ℝ) := by exact_mod_cast hsum
  have htel : ∑ j ∈ Finset.range k, (((pos j : ℤ) : ℝ) - ((pos (j + 1) : ℤ) : ℝ)) =
      (x : ℝ) - (y : ℝ) := by
    have ht0 := Finset.sum_range_sub' (fun i : ℕ => ((pos i : ℤ) : ℝ)) k
    rw [hp0, hpk] at ht0
    simpa using ht0
  have htel2 : (∑ j ∈ Finset.range k, ((pos j : ℝ))) - (∑ j ∈ Finset.range k, ((pos (j + 1) : ℝ))) =
      (x : ℝ) - (y : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    exact htel
  have hsum_rc : ∑ j ∈ Finset.range k, rc j =
      X.d * (q : ℝ) - (k : ℝ) * (X.drift * T) + v * ((x : ℝ) - (y : ℝ)) -
        (k : ℝ) * (T * X.speed v) := by
    calc ∑ j ∈ Finset.range k, rc j =
        ∑ j ∈ Finset.range k, (X.d * ((wts j : ℝ)) +
          v * (((pos j : ℤ) : ℝ) - ((pos (j + 1) : ℤ) : ℝ)) - (X.drift * T + T * X.speed v)) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hrc_eq j]
          ring
      _ = X.d * (∑ j ∈ Finset.range k, ((wts j : ℝ))) +
          v * (∑ j ∈ Finset.range k, (((pos j : ℤ) : ℝ) - ((pos (j + 1) : ℤ) : ℝ))) -
          (k : ℝ) * (X.drift * T + T * X.speed v) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
      _ = X.d * (q : ℝ) - (k : ℝ) * (X.drift * T) + v * ((x : ℝ) - (y : ℝ)) -
          (k : ℝ) * (T * X.speed v) := by
          rw [hsum_w, htel]
          ring
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  have hksum : ∑ _j ∈ Finset.range k, (-(loss_in) / (k : ℝ)) = -(loss_in) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    exact div_mul_cancel₀ _ hkne
  by_cases hex : ∃ j : ℕ, j < k ∧ (-(loss_in) / (k : ℝ)) ≤ rc j
  · obtain ⟨j, hj, hjrc⟩ := hex
    have hrp : Route (X.N ω) (marks (X.B ω)) (X.physical ((j : ℝ) * T)) (pos (j + 1))
        (Ioc (X.physical ((j : ℝ) * T)) (X.physical (((j + 1 : ℕ) : ℝ) * T)))
        (lists j) (pos j) (wts j) := hpieces j hj
    have hst : cuts j ≤ cuts (j + 1) := hcuts_mono (by omega)
    obtain ⟨kmax, hkmax_eq, hw_le⟩ := optimal_of_route hn hst hrp
    set p_piece : ℤ := ⌊(p0 : ℝ) + ν * (((k : ℝ) * T) - (j : ℝ) * T - T)⌋ with hpp_def
    have hp_piece : |(p0 : ℝ) + ν * (((k : ℝ) * T) - (j : ℝ) * T - T) - (p_piece : ℝ)| ≤ 1 := by
      rw [hpp_def]
      have h1 := Int.floor_le ((p0 : ℝ) + ν * (((k : ℝ) * T) - (j : ℝ) * T - T))
      have h2 := Int.lt_floor_add_one ((p0 : ℝ) + ν * (((k : ℝ) * T) - (j : ℝ) * T - T))
      rw [abs_le]
      constructor
      · linarith only [h1]
      · linarith only [h2]
    refine ⟨j, pos j, pos (j + 1), kmax, p_piece, lists j, wts j, hj, hrp, hkmax_eq, ?_, ?_, hpp_def, hw_le⟩
    · exact hjrc
    · obtain ⟨pre_l, suf_l, a_pre, a_suf, hpre, hsuf, hcs_eq, hq_eq⟩ := houter j hj
      have hpre_clean : Route (X.N ω) (marks (X.B ω)) 0 (pos j)
          (Ioc 0 (X.physical ((j : ℝ) * T))) pre_l x a_pre := by
        rw [hc0, hp0] at hpre
        exact hpre
      have hsuf_clean : Route (X.N ω) (marks (X.B ω)) (X.physical (((j + 1 : ℕ) : ℝ) * T)) y
          (Ioc (X.physical (((j + 1 : ℕ) : ℝ) * T)) (X.physical ((k : ℝ) * T))) suf_l (pos (j + 1)) a_suf := by
        rw [hpk] at hsuf
        exact hsuf
      intro s hs0 hsT z later_p earlier_p a_p b_p hlater_p hearlier_p hcat_lm hq_lm
      exact piece_pos_bound hj hT hpre_clean hsuf_clean hcs_eq hq_eq hpos hp_piece
        s hs0 hsT z later_p earlier_p a_p b_p hlater_p hearlier_p hcat_lm hq_lm
  · exfalso
    have hnonempty : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    have hlt : ∀ j ∈ Finset.range k, rc j < -(loss_in) / (k : ℝ) := by
      intro j hj
      apply lt_of_not_ge
      intro hle
      exact hex ⟨j, Finset.mem_range.mp hj, hle⟩
    have hsumlt := Finset.sum_lt_sum_of_nonempty hnonempty hlt
    rw [hsum_rc, hksum] at hsumlt
    have hrew' : -loss_in ≤ X.d * (q : ℝ) - X.drift * ((k : ℝ) * T) +
        v * ((x : ℝ) - (y : ℝ)) - ((k : ℝ) * T) * X.speed v := hrew
    nlinarith only [hsumlt, hrew']

end A3
end Rays
end TetrominoDeposition.Speed
