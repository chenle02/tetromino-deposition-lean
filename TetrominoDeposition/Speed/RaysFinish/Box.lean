/-
Le Chen. The translated cost estimate along a prescribed tube. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysFinish.Transfer

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
namespace TetrominoDeposition.Speed.RaysFinish
open Ages Rays

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {T u ν h V ε a : ℝ} {x y : ℤ}

/-- Position at the i-th cut in units of the horizon scale. -/
def pos (ν T d : ℝ) (p : ℕ → ℤ) (i : ℕ) := ((p i:ℝ)-i*T*ν)/d

def base (k i : ℕ) (T : ℝ) := ((k-1-i : ℕ):ℝ)*T

lemma breach_piece {k : ℕ} (hd : 1 ≤ D X u T) (p : ℕ → ℤ)
    (hp : ∀ j ≤ k, |(p j:ℝ)-0-(j:ℝ)*T*ν| ≤ V * D X u T)
    (i : Fin k) {q : ℝ}
    (hb : ω ∉ breach X u ν h T (V+2) ε (base k i.val T) ⌊(i.val:ℝ)*T*ν⌋)
    (hq : X.HasScore (base k i.val T) T u (p (i.val+1)) (p i.val) ω q) :
    q - T*X.speed u + h/4 * (|(pos ν T (D X u T) p (i.val+1)) -
      pos ν T (D X u T) p i.val| * D X u T) ≤ D X u T * ε := by
  let j := ⌊(i.val:ℝ)*T*ν⌋
  have hj : (j:ℝ) ≤ i.val*T*ν := Int.floor_le _
  have hj' : (i.val:ℝ)*T*ν < j+1 := Int.lt_floor_add_one _
  have hx := abs_le.mp (hp (i.val+1) i.isLt)
  have hy := abs_le.mp (hp i.val i.isLt.le)
  push_cast at hx
  have hbox : box ν (V+2) T (D X u T) (p (i.val+1)-j) (p i.val-j) := by
    unfold box
    push_cast
    rw [abs_le,abs_le]
    constructor <;> constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  have he : |(pos ν T (D X u T) p (i.val+1)) - pos ν T (D X u T) p i.val| * D X u T =
      |((p (i.val+1)-j:ℤ):ℝ)-((p i.val-j:ℤ):ℝ)-T*ν| := by
    have h0 := zero_lt_one.trans_le hd
    unfold pos
    rw [← sub_div,abs_div,abs_of_pos h0,div_mul_cancel₀ _ h0.ne']
    push_cast
    congr 1
    ring
  rw [he]
  exact le_of_not_gt fun H => hb ⟨_,_,hbox,q,by simpa only [j,sub_add_cancel] using hq,H⟩

lemma all_pieces (hc : Cost X u ν h) (k : ℕ) (hk : 1 ≤ k)
    (hV : 0 < V) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, 0 < D X u T →
      X.law.real (⋃ i : Fin k,
        breach X u ν h T (V+2) ε (base k i.val T) ⌊(i.val:ℝ)*T*ν⌋) ≤ 1/8 := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  let δ := (1:ℝ)/8/k
  filter_upwards [breach_small X hc (show 0 < V+2 by positivity) hε
    (show 0 < δ by unfold δ; positivity),eventually_ge_atTop (0:ℝ)] with T ht hT
  intro hd
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
    fun i _ => ht hd (base k i.val T) (by unfold base; positivity)
      ⌊(i.val:ℝ)*T*ν⌋).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact (mul_div_cancel₀ _ hk'.ne').le

end TetrominoDeposition.Speed.RaysFinish
