/-
Le Chen. Unit (iii) AffineTails: greedy decomposition of a passage witness on
`(a, s_top]` along `fstopJ` grid stops on shifted boxes `BoxAt`. Produces a `PC`
piece list (right window first), a `chainTrace` of stop labels and cuts, and the
identity `map Piece.i ps = l_prob ++ e` with `e.length ≤ 1` and `l_prob.length ≤ K`,
together with uniform per-piece `maxScore` bounds `≤ R + (J₀ + δ₀ * G)`. Also
proves structural invariants of `PC` pieces needed for label/displacement counts.
-/

module

public import TetrominoDeposition.Speed.AffineTails.ListFamily
public import TetrominoDeposition.Speed.AffineTails.GridSep
public import TetrominoDeposition.Speed.AffineTails.ShiftBox
public import TetrominoDeposition.Speed.AffineTails.ChainTrace

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

universe v

lemma PC.ne_nil_list {n : Counts} {b : Marks} {BoxAt : Time → ℤ → Finset ℤ}
    {a t : Time} {x y q : ℤ} {ps : List Piece}
    (h : PC (n := n) (b := b) BoxAt a t x y q ps) : ps ≠ [] := by
  cases h with
  | single => simp
  | cons => simp

lemma PC.piece_bounds {n : Counts} {b : Marks} {BoxAt : Time → ℤ → Finset ℤ}
    {a t : Time} {x y q : ℤ} {ps : List Piece}
    (h : PC (n := n) (b := b) BoxAt a t x y q ps) :
    ∀ p ∈ ps, a ≤ p.t0 ∧ p.t1 ≤ t ∧ p.J = BoxAt p.t1 p.i ∧
      ∃ q' : ℤ, passage n b a p.t1 x p.y = (↑q' : WithBot ℤ) := by
  induction h with
  | @single t x y q i hat hyJ hp =>
      intro p hp_mem
      simp only [List.mem_singleton] at hp_mem
      subst p
      exact ⟨le_rfl, le_rfl, rfl, q, hp⟩
  | @cons c t x y q ps z q1 q2 i hac hct hp hp1 hp2 hq hyJ hprev ih =>
      intro p hp_mem
      rw [List.mem_cons] at hp_mem
      rcases hp_mem with hmem | hmem
      · subst p
        exact ⟨hac, le_rfl, rfl, q, hp⟩
      · obtain ⟨h1, h2, h3, h4⟩ := ih p hmem
        exact ⟨h1, le_trans h2 hct, h3, h4⟩

lemma boxAt_label_diff_le (L : ℕ) (sh i y : ℤ) (hy : y ∈ boxAt L sh i) :
    |i * (L : ℤ) - (y + sh)| ≤ (L : ℤ) := by
  rw [mem_boxAt_iff] at hy
  rw [abs_le]
  ring_nf at hy ⊢
  omega

lemma greedy_path_cover {S : Type v} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {N : S → Counts} {B : S → Bits} {read : Counts × Marks → ScoreField}
    (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (u ν hfrac R J₀ G δ₀ δn : ℝ) (hR0 : 0 < R) (hG0 : 0 ≤ G)
    (hδle : δn ≤ δ₀)
    (hJ₀b : ∀ θ ∈ slopes2 hfrac, 4 + 4 * |u + θ| ≤ J₀)
    (hG : ∀ θ ∈ slopes2 hfrac, |velocity P N (marks ∘ B) u + ν * θ| ≤ G)
    {Grid : Finset Time} (Cand : Time → Finset Time) (hCand_le : ∀ t' c, c ∈ Cand t' → c ≤ t')
    (hCand_grid : ∀ t' c, c ∈ Cand t' → c ∈ Grid)
    {s_top : Time} (ω : S) (BoxAt : Time → ℤ → Finset ℤ) (P_label : ℤ → Prop) (P_out : ℤ → Prop)
    {a_fix : Time} {x_fix : ℤ}
    (hP_out_of_passage : ∀ (t' : Time), t' ≤ s_top → a_fix ≤ t' → ∀ (z qz : ℤ),
      passage (N ω) (marks (B ω)) a_fix t' x_fix z = (↑qz : WithBot ℤ) → P_out z)
    (hBox_ex : ∀ t', t' ≤ s_top → ∀ y, P_out y → ∃ i, P_label i ∧ y ∈ BoxAt t' i)
    (hgood : good (N ω)) (he : exactDepth (N ω))
    (hgrid_next_all : ∀ t', t' ≤ s_top → ∀ x : ℝ, 0 ≤ x → x + δn ≤ (t' : ℝ) →
      ∃ g : Time, g ∈ Cand t' ∧ x < (g : ℝ) ∧ (g : ℝ) ≤ x + δn)
    (hshort_all : ∀ t' i, t' ≤ s_top → P_label i →
      ShortRingOK N hfrac (BoxAt t' i) t' s_top δn ω) :
    ∀ (K : ℕ) (t : Time) (i_t y q : ℤ), a_fix ≤ t → t ≤ s_top → y ∈ BoxAt t i_t → P_label i_t →
      passage (N ω) (marks (B ω)) a_fix t x_fix y = (↑q : WithBot ℤ) →
      (Grid.filter (fun g => g < t)).card ≤ K →
      ∃ (ps : List Piece) (l_prob : List ℤ) (cs : List Time) (e : List ℤ),
        PC (n := N ω) (b := marks (B ω)) BoxAt a_fix t x_fix y q ps ∧
        chainTrace Cand
          (fun t' i c => fstopJ P N B read u ν hfrac R (BoxAt t' i) Cand t' c)
          ω t l_prob cs ∧
        List.map Piece.i ps = l_prob ++ e ∧
        e.length ≤ 1 ∧
        l_prob.length ≤ K ∧
        (∀ p ∈ ps, maxScore P N B read u ν p.J (slopes2 hfrac) p.t1 (p.t0 : ℝ) ω ≤
          R + (J₀ + δ₀ * G)) := by
  have hstep_le : ∀ {m : ℝ}, m ≤ R + (J₀ + δn * G) → m ≤ R + (J₀ + δ₀ * G) := by
    intro m hm
    have hdG := mul_le_mul_of_nonneg_right hδle hG0
    linarith
  intro K
  induction K with
  | zero =>
      intro t i_t y q hat ht_top hyJ hi_t hp hK
      have hyP : P_out y := hP_out_of_passage t ht_top hat y q hp
      have hJne : (BoxAt t i_t).Nonempty := ⟨y, hyJ⟩
      rcases endNonStopJ_or_fstopJ (P := P) (N := N) (B := B) (read := read)
          u ν hfrac R (BoxAt t i_t) Cand t ω with hE | ⟨c, hcC, hAc⟩
      · have hmaxE := endNonStopJ_maxScore_le_real_cut (P := P) (N := N) (B := B) (read := read)
          hread_eq u ν hfrac (BoxAt t i_t) hJne J₀ G δn R (le_of_lt hR0) hJ₀b hG t s_top
          ht_top ω hgood he Cand (hCand_le t) (hgrid_next_all t ht_top)
          (hshort_all t i_t ht_top hi_t) hE hat
        refine ⟨[⟨a_fix, t, x_fix, y, q, i_t, BoxAt t i_t⟩], [], [], [i_t],
          PC.single hat hyJ hp, chainTrace.nil, rfl, by simp, by simp, ?_⟩
        intro p hp_mem
        simp only [List.mem_singleton] at hp_mem
        subst p
        exact hstep_le hmaxE
      · have hct_strict : c < t := maxScore_le_of_fstopJ_cut_lt hR0 hJne hread_eq
          hgood he hAc hcC (hCand_le t)
        have hmemf : c ∈ Grid.filter (fun g => g < t) :=
          Finset.mem_filter.mpr ⟨hCand_grid t c hcC, hct_strict⟩
        have hpos := Finset.card_pos.mpr ⟨c, hmemf⟩
        omega
  | succ K ih =>
      intro t i_t y q hat ht_top hyJ hi_t hp hK
      have hyP : P_out y := hP_out_of_passage t ht_top hat y q hp
      have hJne : (BoxAt t i_t).Nonempty := ⟨y, hyJ⟩
      rcases endNonStopJ_or_fstopJ (P := P) (N := N) (B := B) (read := read)
          u ν hfrac R (BoxAt t i_t) Cand t ω with hE | ⟨c, hcC, hAc⟩
      · have hmaxE := endNonStopJ_maxScore_le_real_cut (P := P) (N := N) (B := B) (read := read)
          hread_eq u ν hfrac (BoxAt t i_t) hJne J₀ G δn R (le_of_lt hR0) hJ₀b hG t s_top
          ht_top ω hgood he Cand (hCand_le t) (hgrid_next_all t ht_top)
          (hshort_all t i_t ht_top hi_t) hE hat
        refine ⟨[⟨a_fix, t, x_fix, y, q, i_t, BoxAt t i_t⟩], [], [], [i_t],
          PC.single hat hyJ hp, chainTrace.nil, rfl, by simp, by simp, ?_⟩
        intro p hp_mem
        simp only [List.mem_singleton] at hp_mem
        subst p
        exact hstep_le hmaxE
      · have hct_strict : c < t := maxScore_le_of_fstopJ_cut_lt hR0 hJne hread_eq
          hgood he hAc hcC (hCand_le t)
        have hct : c ≤ t := le_of_lt hct_strict
        by_cases hcaR : (c : ℝ) ≤ (a_fix : ℝ)
        · have hmaxC := fstopJ_maxScore_le_above_real_cut (P := P) (N := N) (B := B)
            (read := read) hread_eq u ν hfrac (BoxAt t i_t) hJne J₀ G δn R (le_of_lt hR0)
            hJ₀b hG t s_top ht_top ω hgood he Cand (hCand_le t) (hgrid_next_all t ht_top)
            (hshort_all t i_t ht_top hi_t) hAc hcC hcaR hat
          refine ⟨[⟨a_fix, t, x_fix, y, q, i_t, BoxAt t i_t⟩], [i_t], [c], [],
            PC.single hat hyJ hp, chainTrace.cons hcC hAc chainTrace.nil, by simp,
            by simp, by simp, ?_⟩
          intro p hp_mem
          simp only [List.mem_singleton] at hp_mem
          subst p
          exact hstep_le hmaxC
        · have hacR : (a_fix : ℝ) < (c : ℝ) := lt_of_not_ge hcaR
          have hac : a_fix ≤ c := by
            apply (NNReal.coe_le_coe).mp
            exact le_of_lt hacR
          obtain ⟨z, q1, q2, hp1, hp2, hq⟩ := passage_split_int hgood hac hct hp
          have hzP : P_out z := hP_out_of_passage c (le_trans hct ht_top) hac z q1 hp1
          obtain ⟨i_z, hi_zP, hiz⟩ := hBox_ex c (le_trans hct ht_top) z hzP
          have hsub : Grid.filter (fun g => g < c) ⊆ Grid.filter (fun g => g < t) := by
            intro g hg
            rw [Finset.mem_filter] at hg ⊢
            exact ⟨hg.1, lt_trans hg.2 hct_strict⟩
          have hss : Grid.filter (fun g => g < c) ⊂ Grid.filter (fun g => g < t) := by
            apply (Finset.ssubset_iff_of_subset hsub).mpr
            refine ⟨c, Finset.mem_filter.mpr ⟨hCand_grid t c hcC, hct_strict⟩, ?_⟩
            intro hc_mem
            exact (lt_irrefl c) (Finset.mem_filter.mp hc_mem).2
          have hc_card : (Grid.filter (fun g => g < c)).card <
              (Grid.filter (fun g => g < t)).card := Finset.card_lt_card hss
          have hcK : (Grid.filter (fun g => g < c)).card ≤ K := by omega
          obtain ⟨ps_sub, l_sub, cs_sub, e_sub, hPC_sub, htr_sub, hmap_sub, he_sub_len,
            hl_sub_len, hmax_sub⟩ :=
            ih c i_z z q1 hac (le_trans hct ht_top) hiz hi_zP hp1 hcK
          have hmax_c := fstopJ_maxScore_le_above_real_cut (P := P) (N := N) (B := B)
            (read := read) hread_eq u ν hfrac (BoxAt t i_t) hJne J₀ G δn R (le_of_lt hR0)
            hJ₀b hG t s_top ht_top ω hgood he Cand (hCand_le t) (hgrid_next_all t ht_top)
            (hshort_all t i_t ht_top hi_t) hAc hcC (le_refl (c : ℝ)) hct
          refine ⟨(⟨c, t, z, y, q2, i_t, BoxAt t i_t⟩ : Piece) :: ps_sub,
            i_t :: l_sub, c :: cs_sub, e_sub,
            PC.cons hac hct hp hp1 hp2 hq hyJ hPC_sub,
            chainTrace.cons hcC hAc htr_sub, ?_, he_sub_len, ?_, ?_⟩
          · change (i_t :: List.map Piece.i ps_sub) = i_t :: (l_sub ++ e_sub)
            rw [hmap_sub]
          · simp only [List.length_cons]
            omega
          · intro p hp_mem
            rw [List.mem_cons] at hp_mem
            rcases hp_mem with hp_eq | hp' 
            · subst p
              exact hstep_le hmax_c
            · exact hmax_sub p hp'

end AffineTails
end TetrominoDeposition.Speed
