/-
Le Chen. The extra power of the reserve covers the choice of representatives. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Variables.UnitRates

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {X Y : AxisZ} {S : Scales} {F : Shape} {V : ℝ → ℝ}
  {T A R v B₀ ε γ Z C u M h ρ E : ℝ} {j m N : ℕ} {I : Band} {o : ZeroOption}
  {a b : Layer} {p : History} {x y : ℤ}

def room (F : Shape) := 6 + F.C*(10+8*F.C)

lemma room_ge (f : F.Valid S V B₀) : 1 ≤ room F := by
  unfold room
  nlinarith [f.C_ge]

lemma fit_room (f : F.Valid S V B₀) (ha : room F ≤ A) (hn : 3 ≤ N)
    (hb : 1 ≤ S.B T) :
    let E := A^2*S.B T
    let U := A^3*S.B T
    let W := A^(N+1)*S.W T
    let M := 3*(A^N*S.W T)+2*U
    let G := A^N*S.B T+F.C*(U+1)
    ∃ L, 2*(2*G+3*E) ≤ L*S.B T ∧ M ≤ W ∧ M+(1+F.C*L)*S.W T ≤ W := by
  dsimp only
  have hA := (room_ge f).trans ha
  have hA' := zero_lt_one.trans_le hA
  have hb' := zero_lt_one.trans_le hb
  have hc := zero_lt_one.trans_le f.C_ge
  have h1 := one_le_pow₀ (n:=N) hA
  have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA (by omega : 2 ≤ N)) hb'.le
  have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA hn) hb'.le
  have h4 : A^3 * S.B T + 1 ≤ 2*(A^N*S.B T) := by
    linarith [one_le_mul_of_one_le_of_one_le h1 hb]
  let L := (10+8*F.C)*A^N
  refine ⟨L,?_,?_⟩
  · unfold L
    linarith [mul_le_mul_of_nonneg_left h4 hc.le]
  have hbw : S.B T ≤ S.W T := by
    change S.B T ≤ S.B T ^ 2
    nlinarith
  have hw := hb'.trans_le hbw
  have h5 := h3.trans (mul_le_mul_of_nonneg_left hbw (by positivity))
  have h6 : 1+F.C*L ≤ (1+F.C*(10+8*F.C))*A^N := by unfold L; linarith
  have h7 := mul_le_mul_of_nonneg_right h6 hw.le
  have h8 := mul_le_mul_of_nonneg_right ha (show 0 ≤ A^N*S.W T by positivity)
  unfold room at h8
  rw [pow_succ A N]
  have h9 : 0 ≤ (1+F.C*L)*S.W T := by unfold L; positivity
  constructor <;> linarith only [h5,h7,h8,h9]

lemma tall_margin {D : ℝ} (hg : 0 < γ) (hd : 2 ≤ D)
    (ha : 2*D*totalCharge γ ≤ A) (hB : 0 ≤ S.B T) :
    A^2*S.B T*totalCharge γ ≤ A^3*S.B T ∧
    2*D*(A^2*S.B T*totalCharge γ) ≤ A^3*S.B T := by
  have hp := zero_le_one.trans (totalCharge_ge hg)
  have hu := mul_le_mul_of_nonneg_right ha (show 0 ≤ A^2*S.B T by positivity)
  have h : 2*D*(A^2*S.B T*totalCharge γ) ≤ A^3*S.B T := by linarith only [hu]
  exact ⟨(le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ 2*D)).trans h,h⟩

end TetrominoDeposition.Shells.Variables
