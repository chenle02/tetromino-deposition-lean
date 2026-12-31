/-
Le Chen. The total dyadic charge on one side is bounded independently of position. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Partition

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

def amount (γ : ℝ) := 2 + 1 / ((2:ℝ)^γ - 1)

variable {s : Bool} {T γ : ℝ} {o : ZeroOption} {a b : Layer}

lemma amount_two (h : 0 < γ) : 2 ≤ amount γ := by
  have := Real.one_lt_rpow (show (1:ℝ) < 2 by norm_num) h
  exact le_add_of_nonneg_right (by positivity)

lemma toll_twice (ht : 0 < T) (hg : 0 < γ) {r : ℝ} (hr : 1 ≤ r) :
    amount γ * toll T γ r + toll T γ r ≤ amount γ * toll T γ (2*r) := by
  have h := Real.one_lt_rpow (show (1:ℝ) < 2 by norm_num) hg
  have h1 : amount γ + 1 ≤ amount γ * 2^γ := by
    have h2 : 1 / ((2:ℝ)^γ - 1) * ((2:ℝ)^γ-1) = 1 := div_mul_cancel₀ _ (by linarith)
    unfold amount
    linarith
  unfold toll
  rw [max_eq_right hr,max_eq_right (show 1 ≤ 2*r by linarith),mul_div_assoc,
    Real.mul_rpow (by norm_num) (by positivity),← mul_assoc]
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (r/T)^γ by positivity)
  rwa [add_mul,one_mul] at h2

lemma radial_split (s : Bool) (o : ZeroOption) {r : ℝ} (hr : 0 < r) :
    ∃ c, IsLayer o c ∧ Start s c ∧ outward s c = r := by
  cases s
  · exact ⟨before (-r),before_layer o _,(earlier (a:=before (-r)) (b:=before 0)
      (show -r < 0 by linarith)).le,neg_neg r⟩
  · exact ⟨after r,after_layer o _,(earlier (a:=after 0) (b:=after r) hr).le,rfl⟩

lemma inner_succ (s : Bool) (n : ℕ) : inner (s,n+1) = radius n := by
  simp [inner, span, level]

lemma radius_succ (n : ℕ) : radius (n+1) = 2 * radius n := by
  simp [radius, pow_succ, mul_comm]

lemma inner_half (s : Bool) (n : ℕ) : inner (s,n) ≤ radius n / 2 := by
  cases n with
  | zero => norm_num [inner, radius]
  | succ n => rw [inner_succ,radius_succ]; linarith

lemma radial_partition (ht : 1 ≤ T) (hg : 0 < γ)
    (ha : IsLayer o a) (hs : Start s a) (n : ℕ)
    (hb : IsLayer o b) (hab : outward s a < outward s b)
    (hlen : outward s b - outward s a ≤ T) (ho : outward s b ≤ radius n) :
    ∃ w, Radial s T γ o a b w ∧ w ≤ amount γ * toll T γ (min (radius n) (4*T)) := by
  have ht' : 0 < T := by linarith
  have hC := amount_two hg
  have ha' := start_nonneg hs
  have single {b : Layer} (hb : IsLayer o b) (hab : outward s a < outward s b)
      (hlen : outward s b - outward s a ≤ T) {n : ℕ} (hi : inner (s,n) ≤ outward s a) (ho : outward s b ≤ radius n) :
      ∃ w, Radial s T γ o a b w ∧ w ≤ amount γ * toll T γ (min (radius n) (4*T)) := by
    exact ⟨_,radial_piece ha hb hs hab n hi ho,
      (toll_mono ht' hg (le_min (by linarith : outward s b - outward s a ≤ radius n)
        (by linarith : outward s b - outward s a ≤ 4*T))).trans
          (le_mul_of_one_le_left (by unfold toll; positivity) (by linarith))⟩
  induction n generalizing b with
  | zero => exact single hb hab hlen (by simpa [inner] using ha') ho
  | succ n ih =>
    by_cases h : outward s b ≤ radius n
    · obtain ⟨w,hp,hw⟩ := ih hb hab hlen h
      exact ⟨_,hp,hw.trans (mul_le_mul_of_nonneg_left (toll_mono ht' hg
        (min_le_min (radius_mono (Nat.le_succ n)) le_rfl)) (by linarith))⟩
    have hb' : radius n < outward s b := lt_of_not_ge h
    by_cases h' : radius n ≤ outward s a
    · exact single hb hab hlen ((inner_succ s n).le.trans h') ho
    have hn : outward s a < radius n := lt_of_not_ge h'
    obtain ⟨c,hc,hcs,he⟩ := radial_split s o (radius_pos n)
    have hr := radial_piece (T:=T) (γ:=γ) hc hb hcs (he.trans_lt hb')
      (n+1) ((inner_succ s n).trans he.symm).le ho
    have hrc := radius_one n
    rw [radius_succ] at ho ⊢
    by_cases hh : radius n ≤ 2*T
    · obtain ⟨w,hp,hw⟩ := ih hc (hn.trans_eq he.symm) (by linarith) he.le
      rw [min_eq_left (by linarith)] at hw
      rw [min_eq_left (by linarith)]
      exact ⟨_,radial_cut hp hr,(add_le_add hw (toll_mono ht' hg (by linarith))).trans
        (toll_twice ht' hg hrc)⟩
    · have hl := radial_piece (T:=T) (γ:=γ) ha hc hs (hn.trans_eq he.symm) n
        ((inner_half s n).trans (by linarith)) he.le
      refine ⟨_,radial_cut hl hr,?_⟩
      have hleft := toll_one ht hg (show outward s c - outward s a ≤ T by linarith)
      have hright := toll_one ht hg (show outward s b - outward s c ≤ T by linarith)
      have hfee : 1 ≤ toll T γ (min (2 * radius n) (4*T)) := by
        apply Real.one_le_rpow _ hg.le
        apply (one_le_div ht').mpr
        exact le_max_of_le_right (le_min (by linarith) (by linarith))
      exact (add_le_add hleft hright).trans ((by linarith : 1+1 ≤ amount γ).trans
        (le_mul_of_one_le_right (by linarith) hfee))

end TetrominoDeposition.Shells.Variables
