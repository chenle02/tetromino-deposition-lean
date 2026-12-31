/-
Le Chen. Unit (iii) AffineTails: finite list-count bound from bounded L1 norm of
adjacent jumps. Maps lists of length `m+1` with bounded head to head-jump pairs
and applies `card_int_vec_le_const_pow` to the jump vectors.
-/
module

public import TetrominoDeposition.Speed.AffineTails.ListCountBound
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section
noncomputable section

open Finset
namespace TetrominoDeposition.Speed.AffineTails

def vecOf (l : List ℤ) (m : ℕ) : Fin m → ℤ := fun j => if h : j.val < l.length then l[j.val] else 0

def jumpsOf : List ℤ → List ℤ
  | [] => []
  | [_] => []
  | a :: b :: l => (b - a) :: jumpsOf (b :: l)

def buildList (h : ℤ) : List ℤ → List ℤ
  | [] => [h]
  | d :: ds => h :: buildList (h + d) ds

lemma jumpsOf_length : ∀ l : List ℤ, (jumpsOf l).length = l.length - 1 := by
  intro l
  induction l with
  | nil => rfl
  | cons a t ih =>
      cases t with
      | nil => rfl
      | cons b t' => simpa [jumpsOf] using ih

lemma buildList_jumpsOf : ∀ (l : List ℤ) (h : ℤ), l ≠ [] → l.headD 0 = h → buildList h (jumpsOf l) = l := by
  intro l
  induction l with
  | nil => intro h hne _; exact (hne rfl).elim
  | cons a t ih =>
      intro h hne hhd
      cases t with
      | nil =>
          simp only [List.headD_cons] at hhd
          rw [← hhd]
          simp [jumpsOf, buildList]
      | cons b t' =>
          simp only [List.headD_cons] at hhd
          rw [← hhd]
          simp only [jumpsOf, buildList]
          have he : a + (b - a) = b := by ring
          rw [he]
          have hih := ih b (by simp) (by simp)
          rw [hih]

lemma list_of_vecOf_injective {m : ℕ} {l1 l2 : List ℤ} (h1 : l1.length = m) (h2 : l2.length = m)
    (heq : vecOf l1 m = vecOf l2 m) : l1 = l2 := by
  apply List.ext_getElem
  · omega
  · intro i hi1 hi2
    have h := congrFun heq ⟨i, by omega⟩
    rw [vecOf, vecOf] at h
    rw [dite_eq_left hi1, dite_eq_left hi2] at h
    exact h

lemma sum_natAbs_vecOf : ∀ (m : ℕ) (l : List ℤ), l.length = m →
    ∑ j : Fin m, (vecOf l m j).natAbs = (l.map Int.natAbs).sum := by
  intro m
  induction m with
  | zero =>
      intro l hl
      cases l with
      | nil => simp
      | cons a t => simp at hl
  | succ m ih =>
      intro l hl
      cases l with
      | nil => simp at hl
      | cons a t =>
          rw [Fin.sum_univ_succ]
          have htl : t.length = m := by simp at hl; omega
          have h0' : ((0 : Fin (m + 1)).val) < (a :: t).length := by simp
          have h0 : vecOf (a :: t) (m + 1) 0 = a := by
            rw [vecOf, dite_eq_left h0']
            rfl
          have hs : ∀ j : Fin m, vecOf (a :: t) (m + 1) j.succ = vecOf t m j := by
            intro j
            have h1 : j.succ.val < (a :: t).length := by
              have hjs : j.succ.val = j.val + 1 := rfl
              rw [hjs, List.length_cons]
              omega
            have h2 : j.val < t.length := by omega
            rw [vecOf, vecOf, dite_eq_left h1, dite_eq_left h2]
            rfl
          simp only [h0, hs, List.map_cons, List.sum_cons]
          rw [ih t htl]


/-- Finite set `S` of integer lists of length `m+1`, with head in `I_head` and
total absolute adjacent difference at most `V` natural, has card `≤ #I_head * A^m`. -/
lemma card_list_l1_le_const_pow {m c0 V : ℕ} {S : Finset (List ℤ)} {I_head : Finset ℤ}
    (hlen : ∀ l ∈ S, l.length = m + 1)
    (hhead : ∀ l ∈ S, l.headD 0 ∈ I_head)
    (hV : ∀ l ∈ S, ((jumpsOf l).map Int.natAbs).sum ≤ V) (hVm : V ≤ c0 * m) :
    (S.card : ℝ) ≤ (I_head.card : ℝ) * ((3 : ℝ) / ((1 : ℝ) / 4) ^ c0) ^ m := by
  classical
  have hjm : ∀ l ∈ S, (jumpsOf l).length = m := by
    intro l hl
    rw [jumpsOf_length, hlen l hl]
    omega
  let fvec : List ℤ → Fin m → ℤ := fun l => vecOf (jumpsOf l) m
  let f : List ℤ → ℤ × (Fin m → ℤ) := fun l => (l.headD 0, fvec l)
  have hmaps : Set.MapsTo f (S : Set (List ℤ)) ((I_head ×ˢ S.image fvec : Finset _)) := by
    intro l hl
    have hlS : l ∈ S := hl
    simp only [Finset.mem_product, Finset.mem_coe] at *
    constructor
    · exact hhead l hlS
    · exact Finset.mem_image_of_mem fvec hlS
  have hinj : Set.InjOn f (S : Set (List ℤ)) := by
    intro l1 hl1 l2 hl2 heq
    have hl1' : l1 ∈ S := hl1
    have hl2' : l2 ∈ S := hl2
    have hheads : l1.headD 0 = l2.headD 0 := congrArg Prod.fst heq
    have hvecs : fvec l1 = fvec l2 := congrArg Prod.snd heq
    have hjeq : jumpsOf l1 = jumpsOf l2 :=
      list_of_vecOf_injective (hjm l1 hl1') (hjm l2 hl2') hvecs
    have hne1 : l1 ≠ [] := by
      have hL := hlen l1 hl1'
      intro h
      rw [h] at hL
      simp at hL
    have hne2 : l2 ≠ [] := by
      have hL := hlen l2 hl2'
      intro h
      rw [h] at hL
      simp at hL
    calc l1 = buildList (l1.headD 0) (jumpsOf l1) := (buildList_jumpsOf l1 _ hne1 rfl).symm
      _ = buildList (l2.headD 0) (jumpsOf l2) := by rw [hheads, hjeq]
      _ = l2 := buildList_jumpsOf l2 _ hne2 rfl
  have hcard_le : S.card ≤ (I_head ×ˢ S.image fvec).card :=
    Finset.card_le_card_of_injOn f hmaps hinj
  rw [Finset.card_product] at hcard_le
  have hVvec : ∀ d ∈ S.image fvec, ∑ j : Fin m, (d j).natAbs ≤ V := by
    intro d hd
    rw [Finset.mem_image] at hd
    obtain ⟨l, hlS, rfl⟩ := hd
    rw [show (fun j : Fin m => (fvec l j).natAbs) = (fun j : Fin m => (vecOf (jumpsOf l) m j).natAbs) from rfl]
    rw [sum_natAbs_vecOf m (jumpsOf l) (hjm l hlS)]
    exact hV l hlS
  have hbase := card_int_vec_le_const_pow (S.image fvec) hVvec hVm
  have hcardR : (S.card : ℝ) ≤ ((I_head.card : ℕ) : ℝ) * ((S.image fvec).card : ℝ) := by
    have h1 : (S.card : ℝ) ≤ (I_head.card : ℝ) * (S.image fvec).card := by exact_mod_cast hcard_le
    exact h1
  exact le_trans hcardR (mul_le_mul_of_nonneg_left hbase (by positivity))

end AffineTails
end TetrominoDeposition.Speed
