module

public import TetrominoDeposition.Cell.FixedMeetLower.Integral

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Cell.MeetBound


lemma geometric {p e u : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (he : 0 ≤ e)
    (hu : u ≤ p) (hb : u ≤ p*p + e) :
    u ≤ p*p + Real.sqrt (p*(1-p)) * Real.sqrt e := by
  have ha : 0 ≤ p*(1-p) := mul_nonneg hp (sub_nonneg.mpr hp')
  rcases le_total e (p*(1-p)) with h|h
  · have hj := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg e)
    rw [Real.mul_self_sqrt he] at hj
    exact hb.trans (add_le_add_right hj _)
  · have hj := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg (p*(1-p)))
    rw [Real.mul_self_sqrt ha] at hj
    linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : Ω → ℝ} {e : ℝ}

def tail (P : Measure Ω) (X : Ω → ℝ) (z : ℝ) := P.real {ω | z < X ω}

def factor (P : Measure Ω) (X : Ω → ℝ) (z : ℝ) :=
  Real.sqrt (tail P X z * (1 - tail P X z))

lemma minimum_bound (hx : Integrable X P) (hy : Integrable Y P)
    (nx : 0 ≤ᵐ[P] X) (ny : 0 ≤ᵐ[P] Y)
    (he : 0 ≤ e) (hi : Integrable (factor P X))
    (hb : ∀ z, P.real {ω | z < X ω ∧ z < Y ω} ≤ tail P X z * tail P X z + e) :
    (∫ ω, min (X ω) (Y ω) ∂P) ≤ (∫ p, min (X p.1) (X p.2) ∂P.prod P) +
      (∫ z, factor P X z) * Real.sqrt e := by
  let Z := fun ω => min (X ω) (Y ω)
  let W := fun p : Ω × Ω => min (X p.1) (X p.2)
  have nz : 0 ≤ᵐ[P] Z := (nx.and ny).mono fun _ h => le_min h.1 h.2
  have nw : 0 ≤ᵐ[P.prod P] W := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae nx,Measure.quasiMeasurePreserving_snd.ae nx]
      with p h₁ h₂
    exact le_min h₁ h₂
  obtain ⟨iz,ez⟩ := tails (X:=Z) (hx.inf hy) nz
  obtain ⟨iw,ew⟩ := tails (X:=W) ((hx.comp_fst P).inf (hx.comp_snd P)) nw
  have h (z : ℝ) : tail P Z z ≤ tail (P.prod P) W z + factor P X z * Real.sqrt e := by
    have h₁ : tail P Z z = P.real {ω | z < X ω ∧ z < Y ω} := by
      simp only [tail,Z,lt_min_iff]
    have h₂ : tail (P.prod P) W z = tail P X z * tail P X z := by
      unfold tail
      rw [← measureReal_prod_prod]
      congr 1
      ext p
      simp [W,lt_min_iff]
    rw [h₁,h₂]
    exact geometric measureReal_nonneg measureReal_le_one he
      (measureReal_mono (fun _ hw => hw.1)) (hb z)
  have im := (hi.mul_const (Real.sqrt e)).integrableOn (s:=Ioi (0:ℝ))
  have hsum := integral_mono iz (iw.add im) h
  simp only [Pi.add_apply] at hsum
  rw [integral_add iw im,ez,ew,integral_mul_const] at hsum
  exact hsum.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (setIntegral_le_integral hi
      (Eventually.of_forall fun _ => Real.sqrt_nonneg _)) (Real.sqrt_nonneg e)) _)

lemma centered (hx : Integrable X P) (hy : Integrable Y P)
    (nx : 0 ≤ᵐ[P] X) (ny : 0 ≤ᵐ[P] Y) (hmean : (∫ ω, Y ω ∂P) = ∫ ω, X ω ∂P)
    (he : 0 ≤ e) (hi : Integrable (factor P X))
    (hb : ∀ z, P.real {ω | z < X ω ∧ z < Y ω} ≤ tail P X z * tail P X z + e) :
    (∫ ω, |X ω - ∫ w, X w ∂P| ∂P) - (∫ ω, |Y ω - X ω| ∂P) ≤
      2 * (∫ z, factor P X z) * Real.sqrt e := by
  rw [abs_mean hx hy,hmean]
  linarith only [independent hx,minimum_bound hx hy nx ny he hi hb]

end TetrominoDeposition.Cell.MeetBound
