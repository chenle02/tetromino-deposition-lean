/-
Le Chen. Unit (iii) AffineTails: real adjacent-difference sum on `jumpsOf` and
its comparison when each label `i` is close to a boundary integer `u`
(`|i*L - u| ≤ L`, expressed by `List.Forall₂`).
-/
module

public import TetrominoDeposition.Speed.AffineTails.ListJumpsCount

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Speed.AffineTails

set_option linter.unusedSectionVars false

def jRealSum (l : List ℤ) : ℝ :=
  List.sum (List.map (fun d : ℤ => |(d : ℝ)|) (jumpsOf l))

lemma jumpsOf_cons2 (a b : ℤ) (l : List ℤ) : jumpsOf (a :: b :: l) = (b - a) :: jumpsOf (b :: l) := rfl

lemma jumpsOf_nil : jumpsOf ([] : List ℤ) = [] := rfl
lemma jumpsOf_single (a : ℤ) : jumpsOf [a] = [] := rfl

lemma jRealSum_cons2 (a b : ℤ) (l : List ℤ) :
    jRealSum (a :: b :: l) = |((b : ℝ)) - ((a : ℝ))| + jRealSum (b :: l) := by
  unfold jRealSum
  rw [jumpsOf_cons2, List.map_cons, List.sum_cons]
  have he : ((b - a : ℤ) : ℝ) = ((b : ℝ)) - ((a : ℝ)) := by push_cast; ring
  rw [he]

lemma jRealSum_zero_len_le_one {l : List ℤ} (hl : l.length ≤ 1) : jRealSum l = 0 := by
  cases l with
  | nil => unfold jRealSum; rw [jumpsOf_nil, List.map_nil, List.sum_nil]
  | cons a t =>
      cases t with
      | nil => unfold jRealSum; rw [jumpsOf_single, List.map_nil, List.sum_nil]
      | cons b t' => simp only [List.length_cons] at hl; omega

lemma jRealSum_nonneg (l : List ℤ) : 0 ≤ jRealSum l := by
  unfold jRealSum
  generalize jumpsOf l = J
  induction J with
  | nil => rw [List.map_nil, List.sum_nil]
  | cons d ds ih =>
      rw [List.map_cons, List.sum_cons]
      have h0 : (0 : ℝ) ≤ |(d : ℝ)| := abs_nonneg _
      linarith

lemma jRealSum_eq_natCast (l : List ℤ) :
    jRealSum l = (((List.map Int.natAbs (jumpsOf l)).sum : ℕ) : ℝ) := by
  induction l with
  | nil => rw [jRealSum, jumpsOf_nil, List.map_nil, List.sum_nil, List.map_nil, List.sum_nil]; simp
  | cons a t ih =>
      cases t with
      | nil => rw [jRealSum, jumpsOf_single, List.map_nil, List.sum_nil, List.map_nil, List.sum_nil]; simp
      | cons b t' =>
          have hnat : List.sum (List.map Int.natAbs (jumpsOf (a :: b :: t'))) =
              (b - a).natAbs + List.sum (List.map Int.natAbs (jumpsOf (b :: t'))) := by
            rw [jumpsOf_cons2, List.map_cons, List.sum_cons]
          rw [jRealSum_cons2, hnat, Nat.cast_add]
          have hih := ih
          rw [hih]
          have habs : |((b : ℝ)) - ((a : ℝ))| = (((b - a).natAbs : ℕ) : ℝ) := by
            have hcast : (((b - a).natAbs : ℕ) : ℝ) = |((b - a : ℤ) : ℝ)| := by simp
            rw [hcast]
            congr 1
            push_cast
            ring
          rw [habs]

lemma jRealSum_le_of_forall2 {L : ℤ} (hL : 0 < L) {l U : List ℤ}
    (hF : List.Forall₂ (fun i u => |i * L - u| ≤ L) l U) :
    jRealSum l * (L : ℝ) ≤ jRealSum U + 2 * (L : ℝ) * ((l.length : ℕ) : ℝ) := by
  induction l generalizing U with
  | nil =>
      rw [jRealSum_zero_len_le_one (by simp)]
      have h1 := jRealSum_nonneg U
      have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
      simp only [List.length_nil, Nat.cast_zero, mul_zero, add_zero]
      linarith
  | cons a t ih =>
      cases t with
      | nil =>
          rw [jRealSum_zero_len_le_one (by simp)]
          have h1 := jRealSum_nonneg U
          have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
          have hlen : (0 : ℝ) ≤ (([a].length : ℕ) : ℝ) := by positivity
          nlinarith
      | cons b t' =>
          cases U with
          | nil =>
              have hl := hF.length_eq
              simp at hl
          | cons u Utail =>
              cases Utail with
              | nil =>
                  have hl := hF.length_eq
                  simp at hl
              | cons v U0 =>
                  have hsplit := List.forall₂_cons.mp hF
                  have hsplit2 := List.forall₂_cons.mp hsplit.2
                  have h1 : |a * L - u| ≤ L := hsplit.1
                  have h2 : |b * L - v| ≤ L := hsplit2.1
                  have htailF : List.Forall₂ (fun i u => |i * L - u| ≤ L) (b :: t') (v :: U0) := hsplit.2
                  have hih := ih htailF
                  rw [jRealSum_cons2, jRealSum_cons2]
                  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
                  have h1r : |(a : ℝ) * L - (u : ℝ)| ≤ (L : ℝ) := by exact_mod_cast h1
                  have h2r : |(b : ℝ) * L - (v : ℝ)| ≤ (L : ℝ) := by exact_mod_cast h2
                  have hstep : |((b : ℝ)) - ((a : ℝ))| * (L : ℝ) ≤ |((v : ℝ)) - ((u : ℝ))| + 2 * (L : ℝ) := by
                    have hmul : |((b : ℝ)) - ((a : ℝ))| * (L : ℝ) =
                        |(((b : ℝ)) - ((a : ℝ))) * (L : ℝ)| := by
                      rw [abs_mul, abs_of_pos hLr]
                    rw [hmul, abs_le]
                    have hprod : (((b : ℝ)) - ((a : ℝ))) * (L : ℝ) =
                        ((b : ℝ) * L - (v : ℝ)) - ((a : ℝ) * L - (u : ℝ)) + ((v : ℝ) - ((u : ℝ))) := by ring
                    have habs1 := abs_le.mp h1r
                    have habs2 := abs_le.mp h2r
                    rw [hprod]
                    constructor
                    · nlinarith [habs1.1, habs1.2, habs2.1, habs2.2, neg_abs_le (((v : ℝ)) - ((u : ℝ)))]
                    · nlinarith [habs1.1, habs1.2, habs2.1, habs2.2, le_abs_self (((v : ℝ)) - ((u : ℝ)))]
                  have hlen : ((a :: b :: t').length : ℝ) =
                      1 + ((b :: t').length : ℝ) := by
                    have e : (a :: b :: t').length = (b :: t').length + 1 := rfl
                    rw [e, Nat.cast_add, Nat.cast_one]
                    ring
                  rw [hlen]
                  nlinarith [hstep, hih]

end TetrominoDeposition.Speed.AffineTails
