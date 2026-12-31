/-
Le Chen. Unit (iii) AffineTails: explicit finite family of integer label lists of
length `m + 1` with head in `I_head` and bounded natural adjacent-jump sum. Gives
membership for all lists with the bounds and the cardinality bound `C_head * A^m`
via `card_list_l1_le_const_pow`. Also proves `jRealSum` prefix monotonicity, a
`Forall₂` prefix extraction, and a geometric sum over `Finset.Icc` bound.
-/

module

public import TetrominoDeposition.Speed.AffineTails.PCExtra
public import TetrominoDeposition.Speed.AffineTails.ListCountBound
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped BigOperators
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

universe v

def S_vec (m V : ℕ) : Finset (Fin m → ℤ) :=
  (Fintype.piFinset (fun _ : Fin m => Finset.Icc (-(V : ℤ)) (V : ℤ))).filter
    (fun d => ∑ j : Fin m, (d j).natAbs ≤ V)

lemma mem_S_vec_of_sum_le {m V : ℕ} {d : Fin m → ℤ}
    (hd : ∑ j : Fin m, (d j).natAbs ≤ V) : d ∈ S_vec m V := by
  classical
  rw [S_vec, Finset.mem_filter]
  refine ⟨?_, hd⟩
  rw [Fintype.mem_piFinset]
  intro j
  rw [Finset.mem_Icc]
  have hnat : (d j).natAbs ≤ V := by
    have hle : (d j).natAbs ≤ ∑ i : Fin m, (d i).natAbs := by
      apply Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
    exact le_trans hle hd
  have hcast : ((d j).natAbs : ℤ) ≤ (V : ℤ) := by exact_mod_cast hnat
  omega

def S_lists (m V : ℕ) (I_head : Finset ℤ) : Finset (List ℤ) :=
  (I_head ×ˢ S_vec m V).image (fun p => buildList p.1 (List.ofFn p.2))

lemma length_buildList : ∀ (ds : List ℤ) (h : ℤ), (buildList h ds).length = ds.length + 1 := by
  intro ds
  induction ds with
  | nil => intro h; rfl
  | cons d ds ih =>
      intro h
      rw [buildList, List.length_cons, List.length_cons, ih]

lemma jumpsOf_cons_buildList : ∀ (ds : List ℤ) (h d : ℤ),
    jumpsOf (h :: buildList (h + d) ds) = d :: ds := by
  intro ds
  induction ds with
  | nil =>
      intro h d
      rw [buildList]
      rw [jumpsOf_cons2, jumpsOf_single]
      have he : h + d - h = d := by omega
      rw [he]
  | cons e ds' ih =>
      intro h d
      have hstep : h :: buildList (h + d) (e :: ds') =
          h :: (h + d) :: buildList (h + d + e) ds' := by rw [buildList]
      rw [hstep, jumpsOf_cons2, ih (h + d) e]
      have he : h + d - h = d := by omega
      rw [he]

lemma jumpsOf_buildList : ∀ (ds : List ℤ) (h : ℤ), jumpsOf (buildList h ds) = ds := by
  intro ds h
  cases ds with
  | nil => rfl
  | cons d ds' =>
      rw [buildList]
      exact jumpsOf_cons_buildList ds' h d

lemma headD_buildList (ds : List ℤ) (h : ℤ) : (buildList h ds).headD 0 = h := by
  cases ds with
  | nil => rfl
  | cons d ds' => rw [buildList]; rfl

lemma ofFn_vecOf (l : List ℤ) (m : ℕ) (hl : l.length = m) : List.ofFn (vecOf l m) = l := by
  apply List.ext_getElem
  · simp [hl]
  · intro i hi1 hi2
    rw [List.getElem_ofFn]
    have hlt : i < l.length := by omega
    rw [vecOf, dite_eq_left hlt]

lemma mem_S_lists_of_spec {m V : ℕ} {I_head : Finset ℤ} {l : List ℤ}
    (hlen : l.length = m + 1) (hhead : l.headD 0 ∈ I_head)
    (hV : (List.map Int.natAbs (jumpsOf l)).sum ≤ V) :
    l ∈ S_lists m V I_head := by
  classical
  rw [S_lists, Finset.mem_image]
  have hjl : (jumpsOf l).length = m := by rw [jumpsOf_length, hlen]; omega
  have hne : l ≠ [] := by
    intro h
    rw [h] at hlen
    simp at hlen
  refine ⟨(l.headD 0, vecOf (jumpsOf l) m), ?_, ?_⟩
  · rw [Finset.mem_product]
    exact ⟨hhead, mem_S_vec_of_sum_le (by
      rw [sum_natAbs_vecOf m (jumpsOf l) hjl]
      exact hV)⟩
  · rw [ofFn_vecOf (jumpsOf l) m hjl]
    exact buildList_jumpsOf l (l.headD 0) hne rfl

lemma S_lists_spec {m V : ℕ} {I_head : Finset ℤ} {l : List ℤ} (hl : l ∈ S_lists m V I_head) :
    l.length = m + 1 ∧ l.headD 0 ∈ I_head ∧ (List.map Int.natAbs (jumpsOf l)).sum ≤ V := by
  classical
  rw [S_lists, Finset.mem_image] at hl
  obtain ⟨⟨h, d⟩, hp, rfl⟩ := hl
  rw [Finset.mem_product] at hp
  obtain ⟨hh, hd⟩ := hp
  rw [S_vec, Finset.mem_filter] at hd
  rw [length_buildList, List.length_ofFn]
  refine ⟨rfl, ?_, ?_⟩
  · rw [headD_buildList]
    exact hh
  · rw [jumpsOf_buildList, List.map_ofFn, List.sum_ofFn]
    exact hd.2

lemma S_lists_card_le {m c0 V : ℕ} {I_head : Finset ℤ} (hVm : V ≤ c0 * m) :
    ((S_lists m V I_head).card : ℝ) ≤
      (I_head.card : ℝ) * ((3 : ℝ) / ((1 : ℝ) / 4) ^ c0) ^ m := by
  apply card_list_l1_le_const_pow
  · intro l hl
    exact (S_lists_spec hl).1
  · intro l hl
    exact (S_lists_spec hl).2.1
  · intro l hl
    exact (S_lists_spec hl).2.2
  · exact hVm

lemma jumpsOf_take : ∀ (l : List ℤ) (k : ℕ), jumpsOf (l.take k) = (jumpsOf l).take (k - 1) := by
  intro l
  induction l with
  | nil =>
      intro k
      rw [List.take_nil, jumpsOf_nil, List.take_nil]
  | cons a t ih =>
      intro k
      cases k with
      | zero => rw [List.take_zero, jumpsOf_nil, List.take_zero]
      | succ k =>
          cases t with
          | nil =>
              have h1 : ([a] : List ℤ).take (k + 1) = [a] := by
                cases k with
                | zero => rfl
                | succ k' => simp
              rw [h1, jumpsOf_single, List.take_nil]
          | cons b t' =>
              cases k with
              | zero =>
                  have h1 : (a :: b :: t').take 1 = [a] := rfl
                  rw [h1, jumpsOf_single]
                  rfl
              | succ k' =>
                  have h1 : (a :: b :: t').take (k' + 1 + 1) = a :: b :: t'.take k' := by
                    rw [List.take_succ_cons, List.take_succ_cons]
                  have h2 : (k' + 1 + 1 - 1) = (k' + 1) := rfl
                  have h3 : (b :: t').take (k' + 1) = b :: t'.take k' := by
                    rw [List.take_succ_cons]
                  rw [h1, jumpsOf_cons2, h2, jumpsOf_cons2, List.take_succ_cons]
                  congr 1
                  rw [← h3]
                  exact ih (k' + 1)

lemma jRealSum_take_le (l : List ℤ) (k : ℕ) : jRealSum (l.take k) ≤ jRealSum l := by
  unfold jRealSum
  rw [jumpsOf_take, List.map_take]
  have hsplit : (List.map (fun d : ℤ => |(d : ℝ)|) (jumpsOf l)).take (k - 1) ++
      (List.map (fun d : ℤ => |(d : ℝ)|) (jumpsOf l)).drop (k - 1) =
      List.map (fun d : ℤ => |(d : ℝ)|) (jumpsOf l) := List.take_append_drop _ _
  have hsum : List.sum ((List.map (fun d : ℤ => |(d : ℝ)|) (jumpsOf l)).take (k - 1)) +
      List.sum ((List.map (fun d : ℤ => |(d : ℝ)|) (jumpsOf l)).drop (k - 1)) =
      List.sum (List.map (fun d : ℤ => |(d : ℝ)|) (jumpsOf l)) := by
    rw [← List.sum_append, hsplit]
  have hnon : (0 : ℝ) ≤
      List.sum ((List.map (fun d : ℤ => |(d : ℝ)|) (jumpsOf l)).drop (k - 1)) := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop hx)
    exact abs_nonneg _
  linarith

lemma forall₂_of_map_eq_append {α β : Type*} {R : α → β → Prop}
    {l₁ : List α} {l₂ : List β} {l_prob e : List α}
    (hmap : l₁ = l_prob ++ e) (hF : List.Forall₂ R l₁ l₂) :
    List.Forall₂ R l_prob (List.take l_prob.length l₂) := by
  rw [hmap] at hF
  have h2 := List.forall₂_take l_prob.length hF
  rw [List.take_left] at h2
  exact h2

lemma pow_le_div_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    q ^ k ≤ q ^ k / (1 - q) := by
  have h1q : (0 : ℝ) < 1 - q := by linarith
  rw [le_div_iff₀ h1q]
  have hp := pow_nonneg hq0 k
  nlinarith [mul_nonneg hp hq0]

lemma sum_pow_Icc_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (a b : ℕ) :
    ∑ m ∈ Finset.Icc a b, q ^ m ≤ q ^ a / (1 - q) := by
  have h1q : (0 : ℝ) < 1 - q := by linarith
  have hset : Finset.Icc a b = Finset.Ico a (b + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hset, Finset.sum_Ico_eq_sum_range]
  have hN : b + 1 - a = b + 1 - a := rfl
  have hmul : ∑ j ∈ Finset.range (b + 1 - a), q ^ (a + j) =
      q ^ a * ∑ j ∈ Finset.range (b + 1 - a), q ^ j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact pow_add q a j
  have hgr : ∀ N : ℕ, ∑ j ∈ Finset.range N, q ^ j ≤ (1 - q)⁻¹ := by
    intro N
    cases N with
    | zero => rw [Finset.range_zero, Finset.sum_empty]; positivity
    | succ M => exact sum_range_geom_le hq0 hq1 M
  rw [hmul]
  calc q ^ a * (∑ j ∈ Finset.range (b + 1 - a), q ^ j)
      ≤ q ^ a * (1 - q)⁻¹ := mul_le_mul_of_nonneg_left (hgr _) (pow_nonneg hq0 a)
    _ = q ^ a / (1 - q) := by rw [div_eq_mul_inv]

lemma pow_eq_exp_log {q : ℝ} (hq : 0 < q) (k : ℕ) :
    q ^ k = Real.exp ((k : ℝ) * Real.log q) := by
  have h := Real.exp_natCast_mul k (Real.log q)
  rw [Real.exp_log hq] at h
  exact h.symm

end AffineTails
end TetrominoDeposition.Speed
