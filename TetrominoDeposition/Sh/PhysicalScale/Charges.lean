/-
Le Chen. II, Chapter 20. Based on Cell.PhysicalStrictDrop modules Charge, Dominate,
PartitionRead, LossPrice and LossPoint.
-/
module

public import TetrominoDeposition.Sh.PhysicalScale.Local

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal Classical

namespace TetrominoDeposition.Sh.PhysicalScale.Drop

open Graphical Cell Endgame
open Cell.PhysicalStrictDrop Cell.PhysicalStrictDrop.Reader

section
variable {n : Counts} {a : Marks} {G : Reader} {w t : Time}
  {v b ζ p l z : ℝ} {k y r : ℤ}

/-- The penalty pays for the change of record and the new offset,
after subtracting the offset already paid for at the previous step. -/
lemma sqCharge_step (hn : good n) (hg : sqReads G t v b ζ p l)
    (hb : 0 < b) (hz : 0 < ζ) (hl : 0 < l)
    (hw : r ∈ prices n a w (w+t) k y) (hy : |(y:ℝ) - z| ≤ ζ*b^2) :
    ∃ i : ℤ, |(k:ℝ) - (z + (1+ζ*i)*b^2)| ≤ ζ*b^2 ∧
      charge t v b p k y r - l * offset b y z ≤
        G w z (n,a) - l*ζ/3*|(i:ℝ)| - l * offset b k (z + (1+ζ*i)*b^2) := by
  obtain ⟨i,hi,he⟩ := next_band hb hz k y z
  have h : charge t v b p k y r + l * |((k:ℝ)-y)/b^2 - 1| ≤ G w z (n,a) :=
    (hg.best w z n a hn).2 ⟨k,y,r,hw,hy,rfl⟩
  exact ⟨i,hi,by linarith only [h,mul_le_mul_of_nonneg_left he hl.le]⟩

end

section
variable {n : Counts} {a : Marks} {G : Reader} {t : Time}
  {v b ζ p l θ : ℝ}

lemma sqPath_bound (hn : good n) (hg : sqReads G t v b ζ p l)
    (hb : 0 < b) (hz : 0 < ζ) (hl : 0 < l) (ht : 0 < θ)
    {j : ℕ} {x y q : ℤ} {z : ℝ} (hw : q ∈ prices n a 0 (j*t) x y)
    (hy : |(y:ℝ) - z| ≤ ζ*b^2) :
    ENNReal.ofReal (Real.exp (θ * (pathScore t v b p j x y q - l * offset b y z))) ≤
      partition G t b θ l ζ (n,a) j z := by
  induction j generalizing y q z with
  | zero =>
    obtain ⟨cs,hr⟩ := hw
    rw [Nat.cast_zero,zero_mul] at hr
    obtain ⟨⟨_,hr⟩,rfl⟩ := hr
    cases hr with
    | stop =>
      simp only [pathScore,List.length_nil,Nat.cast_zero,zero_mul,NNReal.coe_zero,Int.cast_zero,
        sub_self,mul_zero,zero_add,zero_div,zero_sub,partition]
      have h : 0 ≤ offset b x z := by unfold PhysicalStrictDrop.offset; positivity
      exact (ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos ht.le (neg_nonpos.mpr (mul_nonneg hl.le h))))).trans_eq
          ENNReal.ofReal_one
    | step hu => exact (not_lt_of_ge hu.2 hu.1).elim
  | succ j ih =>
    obtain ⟨cs,hr⟩ := hw
    rw [Nat.cast_succ,add_mul,one_mul] at hr
    obtain ⟨k,late,early,u,r,hr',hu,_,rfl⟩ :=
      split_word (show (0:Time) ≤ j*t from bot_le) le_self_add hr
    obtain ⟨i,hi,he⟩ := sqCharge_step hn hg hb hz hl (w := j*t) (k := k) (r := r)
      ⟨late,hr'⟩ hy
    have h := ih (q := u) ⟨early,hu⟩ hi
    rw [score_split t v b p j x k,partition]
    refine (exp_step (i := i) (l := l) (ζ := ζ) ht ?_).trans
      (mul_le_mul_right (le_trans (mul_le_mul_right h _) (le_tsum (fun u : ℤ =>
        penalty θ l ζ u * partition G t b θ l ζ (n,a) j (z + (1+ζ*u)*b^2)) i)) _)
    linarith only [he]

end

section
variable {G : Reader} {t : Time} {v b ζ p l : ℝ}

lemma sqFactor_meas (hg : sqReads G t v b ζ p l) (w : Time) (θ z : ℝ) :
    Measurable (factor G w θ z) :=
  ((hg.meas w z).const_mul θ).exp.ennreal_ofReal

lemma sqPartition_meas (hg : sqReads G t v b ζ p l) (θ : ℝ) (j : ℕ) (z : ℝ) :
    Measurable (fun X => partition G t b θ l ζ X j z) := by
  induction j generalizing z with
  | zero => simp only [partition]; exact measurable_const
  | succ j ih =>
    simp only [partition]
    exact (sqFactor_meas hg (j*t) θ z).mul
      (Measurable.tsum fun i => (ih (z + (1 + ζ * (i:ℤ)) * b ^ 2)).const_mul _)

lemma sqEarlier_meas (hg : sqReads G t v b ζ p l) (θ : ℝ) (j : ℕ) (z : ℝ) :
    Measurable (earlier G t b θ l ζ j z) := by
  unfold earlier
  exact Measurable.tsum fun i =>
    (sqPartition_meas hg θ j (z + (1 + ζ * (i:ℤ)) * b ^ 2)).const_mul _

/-- A stop after all j intervals leaves every term unchanged. -/
lemma sqPartition_stopped (hg : sqReads G t v b ζ p l) (θ : ℝ) {n : Counts}
    (hn : ∀ i, Monotone (n i)) (a : Marks) (j : ℕ) (z : ℝ) {u : Time}
    (hu : j*t ≤ u) :
    partition G t b θ l ζ (stopped n a u) j z = partition G t b θ l ζ (n,a) j z := by
  induction j generalizing z with
  | zero => simp [partition]
  | succ j ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hu
    have hj : j*t ≤ u := le_trans le_self_add hu
    obtain ⟨F,_,hF⟩ := hg.past (j*t) z
    have he : G (j*t) z (stopped n a u) = G (j*t) z (n,a) := by
      rw [hF (stopped n a u).1 (stopped n a u).2,hF n a,Graphical.stop_twice hn a hu]
    simp only [partition,he,fun y => ih y hj]

end

section
variable {w t : Time} {n : Counts} {a : Marks} {x y q : ℤ} {cs : List ℤ}
  {v b p l ζ z τ d r : ℝ}

/-- The physical input is the junction at the left end of the slab. -/
lemma sqInput_objective (hb : 0 < b) (hr : word n a w y (Ioc w (w+t)) cs x q)
    (hy : |(y : ℝ) - z| ≤ b^2) :
    ((q : ℝ) - (t : ℝ)*v)/b + τ * |((x : ℝ) - y)/b^2| ∈
      sqModObjSet n a w t v b τ z := by
  have hzero : word n a w x (Ioc w w) [] x 0 :=
    ⟨⟨_,.stop fun _ hu => (not_lt_of_ge hu.2 hu.1).elim⟩,rfl⟩
  refine ⟨x,y,q,cs,w,false,x,hr,hy,⟨le_rfl,le_self_add⟩,?_,?_⟩
  · exact ⟨cs,[],q,0,hr,hzero,(List.append_nil _).symm,(zero_add _).symm⟩
  · rw [abs_div, abs_of_pos (pow_pos hb 2)]

end

lemma sqLoss_cover {n : Counts} {m : Marks} {w t : Time}
    {ζ v b z p l e K L Y H H₂ H₄ X : ℝ} {A : Prop}
    (hb : 0 < b) (hζ : 0 < ζ) (hz : ζ < 1/8) (hl : 0 < l) (hp : l < p) (he : 0 < e)
    (hx : X ∈ sqValues n m w t v b ζ p l z)
    (hconf : ¬ A → ∀ (x y q : ℤ) (cs : List ℤ),
        word n m w y (Ioc w (w+t)) cs x q →
        |(y:ℝ) - z| ≤ ζ * b^2 →
        -L ≤ ((q:ℝ) - (t:ℝ)*v)/b →
        1-ζ/4 ≤ ((x:ℝ)-y)/b^2 →
        sqInPhysicalStrip n m w t z b ζ cs x y q ∧ ((x:ℝ)-y)/b^2 ≤ 1+e)
    (hy : IsGreatest (sqPhysicalStripValues n m w t z v b ζ K) Y)
    (hf : ∀ x y q : ℤ, q ∈ prices n m w (w+t) x y →
      |(y:ℝ) - z| ≤ b^2 → ((q:ℝ)-(t:ℝ)*v)/b ≤ H)
    (hu : ∀ u : ℝ, u ∈ sqModObjSet n m w t v b (2*(p+l)) z → u ≤ H₂)
    (ha : ∀ u : ℝ, u ∈ sqModObjSet n m w t v b (p+l) z → u ≤ H₄) :
    X ≤ H - (p-l) * (ζ/4) ∨ X ≤ H₂/2 - L/2 ∨
      X ≤ Y + (p+l)*e ∨ A ∧ X ≤ H₄ := by
  obtain ⟨x,y,q,⟨cs,hr⟩,hwin,rfl⟩ := hx
  have hwide := hwin.trans (mul_le_of_le_one_left (sq_nonneg b)
    (show ζ ≤ 1 by linarith only [hz]))
  let d := ((x:ℝ)-y)/b^2
  unfold objective
  by_cases hlow : d < 1-ζ/4
  · left
    have h := price_below hp hlow hζ
    unfold d at h
    linarith only [h,hf x y q ⟨cs,hr⟩ hwide]
  right
  have h := price_range hl hp d
  unfold d at h
  by_cases hbad : ((q:ℝ) - (t:ℝ)*v)/b < -L
  · left
    linarith only [h,hbad,hu _ (sqInput_objective hb hr hwide)]
  right
  by_cases hA : A
  · exact .inr ⟨hA,by linarith only [h,ha _ (sqInput_objective hb hr hwide)]⟩
  left
  obtain ⟨hs,hd⟩ := hconf hA x y q cs hr hwin (not_lt.mp hbad) (not_lt.mp hlow)
  have huY : ((q:ℝ) - (t:ℝ)*v)/b ≤ Y :=
    hy.2 (Or.inr ⟨x,y,q,cs,hr,hs,rfl⟩)
  have hpe := price_above hl hp he.le (show d - 1 ≤ e by unfold d; linarith only [hd])
  unfold d at hpe
  linarith only [huY,hpe]

end TetrominoDeposition.Sh.PhysicalScale.Drop
