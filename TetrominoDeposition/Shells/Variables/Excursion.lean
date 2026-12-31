/-
Le Chen. At a fixed time scale the dual pays for the absolute excursion. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.SlabTransfer

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {X Y : AxisZ} {S : Scales} {F : Shape} {V : ℝ → ℝ}
  {T A R v B₀ ε γ Z C u M h ρ E : ℝ} {j m N : ℕ} {I : Band} {o : ZeroOption}
  {a b : Layer} {p : History} {x y : ℤ}

def LinearAt (S : Scales) (F : Shape) (T : ℝ) :=
  ∀ x, S.W T ≤ |x| → S.B T * (|x| / S.W T) / F.C ≤ F.Φ T x

def PolyAt (S : Scales) (F : Shape) (T : ℝ) :=
  ∀ x, |x| ≤ F.q * T → F.Φ T x ≤ F.C * S.B T * (1+|x|/S.W T)^F.m

lemma LinearAt.disp (lin : LinearAt S F T) (s : S.Physical V) (f : F.Valid S V B₀)
    (ht : 0 < T) {z L : ℝ} (hh : 0 ≤ h) (hl : h ≤ T)
    (hcost : F.Φ h z ≤ L*S.B T) :
    |z| ≤ (1+F.C*L)*S.W T := by
  have hb := s.pos _ ht
  have hw := s.W_pos ht
  have hc := zero_lt_one.trans_le f.C_ge
  have hp := nonneg_of_mul_nonneg_left ((f.nonneg _ _ hh).trans hcost) hb
  rcases le_total |z| (S.W T) with hsmall|hlarge
  · exact hsmall.trans (le_mul_of_one_le_left hw.le (le_add_of_nonneg_right (by positivity)))
  have h1 := (lin z hlarge).trans ((f.decreasing _ _ _ hh hl).trans hcost)
  have h2 := (div_le_iff₀ hc).mp h1
  have h3 := le_of_mul_le_mul_left
    (h2.trans_eq (by ring : L * S.B T * F.C = S.B T * (F.C*L))) hb
  exact (div_le_iff₀ hw).mp (h3.trans (le_add_of_nonneg_left zero_le_one))

lemma half_price (f : F.Valid S V B₀) (he : ε ≤ 1/2)
    {z r e : ℝ} (hh : 0 ≤ h) (hp : (1-ε)*F.Φ h z - e ≤ r) :
    F.Φ h z ≤ 2*(r+e) := by
  linarith [mul_le_mul_of_nonneg_right he (f.nonneg _ z hh)]

lemma toll_sq (ht : 1 ≤ T) (hg : 0 < γ) (hh : h ≤ T) :
    toll T γ h ^ 2 ≤ 1 := by
  have : 0 < T := by linarith
  have h0 : 0 ≤ toll T γ h := by unfold toll; positivity
  exact (pow_le_pow_left₀ h0 (toll_one ht hg hh) 2).trans (by norm_num)

lemma Single.price (H : Single F I v ε T γ E M Y)
    (f : F.Valid S V B₀) (he : ε ≤ 1/2) (ht : 1 ≤ T) (hg : 0 < γ) (hE : 0 ≤ E)
    (hp : Endpoints Y none a b x y p) (hl : left I ≤ time a)
    (hr : time b ≤ right I) (hh : time b - time a ≤ T)
    (hm : min |(x:ℝ)| |(y:ℝ)| ≤ M) :
    F.Φ (time b-time a) ((y:ℝ)-x) ≤ 2*(p.cost v + E) := by
  have hv := hp
  rcases hv with ⟨⟨hv,rfl,rfl⟩,_,_⟩
  have h := (H _ _ hv.1 hv.2.1 hv.2.2.1 hl hr hh _ _ hm).1 _ hp
  exact half_price f he (sub_nonneg.mpr (time_mono hv.2.2.1))
    ((sub_le_sub_left (mul_le_of_le_one_right hE (toll_sq ht hg hh)) _).trans h)

lemma from_anchor {x y r s t : ℝ} (hx : |x| ≤ r) (hy : |y-x| ≤ s) (h : r+s ≤ t) :
    |y| ≤ t := by
  have ha := abs_add_le x (y-x)
  rw [add_sub_cancel] at ha
  exact ha.trans ((add_le_add hx hy).trans h)

end TetrominoDeposition.Shells.Variables
