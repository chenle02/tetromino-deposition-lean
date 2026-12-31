/- Le Chen. Localization and moment bounds share the same quadratic estimate. -/
module

public import TetrominoDeposition.Goe.GeoBrownian.Envelope
public import TetrominoDeposition.Goe.GeoBrownian.Parabola

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set
namespace TetrominoDeposition.Goe.Geo.Tilt

variable {a D u M : ℝ} {n L : ℕ} {rev : Bool} {w : Weights} {x : ℤ} {s : Sample}

def Errors (n L : ℕ) (rev : Bool) (w : Weights) (x : ℤ) (e : ℝ) : Prop :=
  ∀ k ∈ window L rev x, |bill n L rev w x k - base n L rev w x k| ≤ e

def Small (n : ℕ) (s : Sample) (M u : ℝ) : Prop :=
  ∀ i, |scaledH n s i| ≤ M * (u + |pos n i|)

lemma peak_upper (ha : 0 < a) (hs : Small n s M u)
    (he : Envelope a D u n L rev w x) (hb : Errors n L rev w x 1) {k : ℤ}
    (hk : k ∈ window L rev x) :
    offer n L rev w (scaledH n s) x k ≤
      (M+D)*u + 1 + M^2/a + a*(pos n x)^2 - a/4*(pos n k)^2 := by
  refine le_trans ?_ (complete ha ((M+D)*u + 1) M (pos n x) (pos n k))
  have ht : (if rev then -scaledH n s k else scaledH n s k) ≤ M * (u + |pos n k|) := by
    split
    · exact neg_le.mp (abs_le.mp (hs k)).1
    · exact (abs_le.mp (hs k)).2
  unfold offer
  linarith only [ht,he.2 k hk,(abs_le.mp (hb k hk)).2]

lemma peak_lower (hs : Small n s M u) (he : Envelope a D u n L rev w x)
    (hb : Errors n L rev w x 1) :
    -(M * (u + |pos n x|) + D*u + 1) ≤ best n L rev w (scaledH n s) x := by
  refine le_trans ?_ ((best_spec _ _ _ _ _ _).2 ⟨x,self_window ..,rfl⟩)
  have ht : -(M * (u + |pos n x|)) ≤ (if rev then -scaledH n s x else scaledH n s x) := by
    split
    · exact neg_le_neg (abs_le.mp (hs x)).2
    · exact (abs_le.mp (hs x)).1
  unfold offer
  linarith only [ht,he.1,(abs_le.mp (hb x (self_window ..))).1]

lemma peak_zero (ha : 0 < a) (hu : 1 ≤ u) (hs : Small n s M u)
    (he : Envelope a D u n L false w 0) :
    |best n L false w (scaledH n s) 0| ≤ (M + D + 1 + M^2/a)*u := by
  have hb : Errors n L false w 0 1 := fun _ _ => by simp [base,bill]
  have hl := peak_lower hs he hb
  have hpos : pos n 0 = 0 := by simp [pos_eq]
  obtain ⟨k,hk,h⟩ := (best_spec n L false w (scaledH n s) 0).1
  have ht := peak_upper ha hs he hb hk
  rw [hpos,abs_zero] at hl
  rw [hpos,h] at ht
  have hq : 0 ≤ M^2/a := by positivity
  have hz : 0 ≤ a/4*(pos n k)^2 := by positivity
  rw [abs_le]
  constructor <;> nlinarith

lemma localized (ha : 0 < a) (hm : 0 ≤ M) (hs : Small n s M u)
    (he : Envelope a D u n L rev w x) (hb : Errors n L rev w x 1) {R : ℝ}
    (hx : |pos n x| ≤ R) :
    ∃ k ∈ window L rev x,
      offer n L rev w (scaledH n s) x k = best n L rev w (scaledH n s) x ∧
      |pos n k| ≤ Real.sqrt (4 * ((M+D)*u+1+M^2/a+a*R^2 - -(M*(u+R)+D*u+1))/a) := by
  obtain ⟨k,hk,h⟩ := (best_spec n L rev w (scaledH n s) x).1
  refine ⟨k,hk,h,locate ha ?_⟩
  have ht := peak_upper ha hs he hb hk
  rw [h] at ht
  have hq : (pos n x)^2 ≤ R^2 := by rw [← sq_abs]; gcongr
  linarith only [ht,peak_lower hs he hb,mul_le_mul_of_nonneg_left hx hm,
    mul_le_mul_of_nonneg_left hq ha.le]

end TetrominoDeposition.Goe.Geo.Tilt
