/-
Le Chen. Seven slopes tested at two outputs give two starts in reverse order, except with
probability at most 28 (2+T)^(-12). Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.CellAgesUnits
public import TetrominoDeposition.Ages.Reversal
public import TetrominoDeposition.Ages.SlabScore

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ages.CellAgesProof

open Graphical Cell

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

/-- All tests succeed: seven slopes, outputs 0 and N, error at most W. -/
def tests (X : Diagram Ω) (z T b r W : ℝ) (N : ℕ) : Set Ω :=
  {ω | ∀ j ∈ Finset.Icc (-3:ℤ) 3, ∀ y ∈ ({0,(N:ℤ)} : Finset ℤ),
    |X.score z T (b+j*r) y ω - T * X.speed (b+j*r)| ≤ W}

/-- The two tilted winners start in reverse order, and each loses at most
(2K+1) T r m when scored at the slope b. -/
lemma tests_reversal {z T b r m K : ℝ} {N : ℕ} {ω : Ω} (hn : good (X.N ω))
    (hd : exactDepth (X.N ω)) (hr : 0 < r) (hT : 0 < T) (hm : 0 < m) (hN : (N:ℝ) ≤ T*m/2)
    (hconv : ∀ x, 2 * X.speed x ≤ X.speed (x+r) + X.speed (x-r))
    (h1 : m*r ≤ (X.speed (b+2*r) - X.speed (b+r)) - (X.speed (b-r) - X.speed (b-2*r)))
    (h2 : (X.speed (b+3*r) - X.speed (b+2*r)) - (X.speed (b-2*r) - X.speed (b-3*r)) ≤ K*m*r)
    (hω : ω ∈ tests X z T b r (T*r*m/32) N) :
    ω ∈ X.reversal z T b ((2*K+1)*(T*r*m)) N := by
  have t0 : ∀ j ∈ Finset.Icc (-3:ℤ) 3, |X.score z T (b+j*r) 0 ω - T * X.speed (b+j*r)| ≤ T*r*m/32 :=
    fun j hj => hω j hj 0 (by simp)
  have tN : ∀ j ∈ Finset.Icc (-3:ℤ) 3, |X.score z T (b+j*r) N ω - T * X.speed (b+j*r)| ≤ T*r*m/32 :=
    fun j hj => hω j hj N (by simp)
  have a1 := abs_le.1 (t0 1 (by decide))
  have a2 := abs_le.1 (t0 2 (by decide))
  have a3 := abs_le.1 (t0 3 (by decide))
  have b1 := abs_le.1 (tN (-1) (by decide))
  have b2 := abs_le.1 (tN (-2) (by decide))
  have b3 := abs_le.1 (tN (-3) (by decide))
  push_cast at a1 a2 a3 b1 b2 b3
  rw [one_mul] at a1
  rw [show b + -1*r = b-r by ring] at b1
  rw [show b + -2*r = b-2*r by ring] at b2
  rw [show b + -3*r = b-3*r by ring] at b3
  obtain ⟨i, hi⟩ := X.score_winner hn hd z T (b+2*r) 0
  obtain ⟨j, hj⟩ := X.score_winner hn hd z T (b-2*r) N
  have i1 := (hi.tilt (b+r)).le_score hn hd
  have i3 := (hi.tilt (b+3*r)).le_score hn hd
  have j1 := (hj.tilt (b-r)).le_score hn hd
  have j3 := (hj.tilt (b-3*r)).le_score hn hd
  push_cast at i1 i3 j1 j3
  set g := X.speed
  have c0 := hconv b
  have c1 := hconv (b+r)
  have c2 := hconv (b+2*r)
  have d1 := hconv (b-r)
  have d2 := hconv (b-2*r)
  rw [show b+r+r = b+2*r by ring, show b+r-r = b by ring] at c1
  rw [show b+2*r+r = b+3*r by ring, show b+2*r-r = b+r by ring] at c2
  rw [show b-r+r = b by ring, show b-r-r = b-2*r by ring] at d1
  rw [show b-2*r+r = b-r by ring, show b-2*r-r = b-3*r by ring] at d2
  -- the displacements, multiplied by r
  have D1 : T*(g (b+2*r) - g (b+r)) - 2*(T*r*m/32) ≤ r*(i:ℝ) := by linarith
  have D2 : r*(i:ℝ) ≤ T*(g (b+3*r) - g (b+2*r)) + 2*(T*r*m/32) := by linarith
  have E1 : r*((j:ℝ)-N) ≤ T*(g (b-r) - g (b-2*r)) + 2*(T*r*m/32) := by linarith
  have E2 : T*(g (b-2*r) - g (b-3*r)) - 2*(T*r*m/32) ≤ r*((j:ℝ)-N) := by linarith
  have m1 := mul_le_mul_of_nonneg_left h1 hT.le
  have m2 := mul_le_mul_of_nonneg_left h2 hT.le
  have hP : 0 < T*r*m := by positivity
  have hji : j ≤ i := by
    have hNr := mul_le_mul_of_nonneg_left hN hr.le
    have : 0 < r*((i:ℝ)-j) := by linarith
    have h3 := (mul_pos_iff_of_pos_left hr).1 this
    have : (j:ℝ) < i := by linarith
    exact (by exact_mod_cast this : j < i).le
  have s1 := mul_le_mul_of_nonneg_left (show 2*(g (b+3*r) - g (b+2*r)) - (g (b+2*r) - g b) ≤
    2*((g (b+3*r) - g (b+2*r)) - (g (b-2*r) - g (b-3*r))) by linarith) hT.le
  have s2 := mul_le_mul_of_nonneg_left (show (g b - g (b-2*r)) - 2*(g (b-2*r) - g (b-3*r)) ≤
    2*((g (b+3*r) - g (b+2*r)) - (g (b-2*r) - g (b-3*r))) by linarith) hT.le
  refine ⟨i, j, hji, ⟨_, hi.tilt b, ?_⟩, ⟨_, hj.tilt b, ?_⟩⟩
  · push_cast
    change T * g b - _ ≤ _
    linarith
  · push_cast
    change T * g b - _ ≤ _
    linarith

/-- The probability that some test fails. -/
lemma tests_fail {a c C Cb z T b r m A : ℝ} {N : ℕ} (hs : X.ScoreBounds a c C) (hc : 0 < c)
    (hT : 1 ≤ T) (hA : 0 < A) (hAb : 64*Cb ≤ A) (hAc : 12*4096 ≤ c*A^2)
    (hrm : 0 ≤ r*m) (hrm2 : r*m ≤ 2)
    (hsize : A * Real.sqrt (T * Real.log (2+T)) ≤ T*r*m)
    (hband : ∀ j ∈ Finset.Icc (-3:ℤ) 3, |b+j*r| ≤ a)
    (hbias : ∀ j ∈ Finset.Icc (-3:ℤ) 3,
      0 ≤ T * X.speed (b+j*r) - X.mean T (b+j*r) ∧
      T * X.speed (b+j*r) - X.mean T (b+j*r) ≤ Cb * Real.sqrt (T * Real.log (2+T))) :
    X.law.real (tests X z T b r (T*r*m/32) N)ᶜ ≤ 28 * ((2+T)^12)⁻¹ := by
  have hT0 : 0 < T := by linarith
  have hl := one_le_log hT
  set R := Real.sqrt (T * Real.log (2+T)) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hRR : R^2 = T * Real.log (2+T) := Real.sq_sqrt (by positivity)
  let I := Finset.Icc (-3:ℤ) 3 ×ˢ ({0,(N:ℤ)} : Finset ℤ)
  let F : ℤ × ℤ → Set Ω := fun p =>
    {ω | T*r*m/64 < |X.score z T (b+p.1*r) p.2 ω - X.mean T (b+p.1*r)|}
  have hsub : (tests X z T b r (T*r*m/32) N)ᶜ ⊆ ⋃ p ∈ I, F p := by
    intro ω hω
    simp only [tests, mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨j, hj, y, hy, h⟩ := hω
    refine mem_iUnion₂.2 ⟨(j,y), Finset.mem_product.2 ⟨hj,hy⟩, ?_⟩
    obtain ⟨b1, b2⟩ := hbias j hj
    have h3 := abs_add_le (X.score z T (b+j*r) y ω - X.mean T (b+j*r))
      (X.mean T (b+j*r) - T * X.speed (b+j*r))
    rw [sub_add_sub_cancel, abs_sub_comm (X.mean T _), abs_of_nonneg b1] at h3
    have h4 : 64*Cb*R ≤ A*R := by gcongr
    change T*r*m/64 < _
    linarith
  have hexp : Real.exp (-c * min ((T*r*m/64)^2/T) (T*r*m/64)) ≤ ((2+T)^12)⁻¹ := by
    have hx0 : 0 ≤ T*r*m/64 := by rw [mul_assoc]; positivity
    have hx1 : T*r*m/64 ≤ T := by rw [mul_assoc]; nlinarith
    have hmin : (T*r*m/64)^2/T ≤ T*r*m/64 := by
      rw [div_le_iff₀ hT0, sq]; gcongr
    have hlow : 12 * Real.log (2+T) ≤ c * ((T*r*m/64)^2/T) := by
      rw [← mul_div_assoc, le_div_iff₀ hT0]
      have h5 : (A*R)^2 ≤ (T*r*m)^2 := pow_le_pow_left₀ (by positivity) hsize 2
      calc 12 * Real.log (2+T) * T = 12 * R^2 := by rw [hRR]; ring
        _ ≤ (c*A^2/4096) * R^2 := by gcongr; linarith
        _ = c * ((A*R)^2/4096) := by ring
        _ ≤ c * ((T*r*m)^2/4096) := by gcongr
        _ = c * (T*r*m/64)^2 := by ring
    rw [min_eq_left hmin, ← Real.exp_log (show 0 < ((2+T)^12)⁻¹ by positivity), Real.log_inv,
      Real.log_pow, Real.exp_le_exp]
    push_cast
    linarith
  have hF : ∀ p ∈ I, X.law.real (F p) ≤ 2 * ((2+T)^12)⁻¹ := fun p hp => by
    obtain ⟨hj, -⟩ := Finset.mem_product.1 hp
    have hms : MeasurableSet {x : ℝ | T*r*m/64 < |x - X.mean T (b+p.1*r)|} :=
      measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (measurable_id.sub measurable_const))
    have he : X.law.real (F p) = X.law.real
        {ω | T*r*m/64 < |X.score 0 T (b+p.1*r) 0 ω - X.mean T (b+p.1*r)|} := by
      rw [measureReal_def, measureReal_def]
      exact congrArg _ ((X.score_law Speed.lineInput.{v} z T (b+p.1*r) p.2).measure_mem_eq hms)
    rw [he]
    have h6 := (hs.1 (b+p.1*r) ((hband p.1 hj).trans (by linarith))).2.2.2 T hT0 (T*r*m/64)
      (by rw [mul_assoc]; positivity)
    exact h6.trans (by gcongr)
  have hcard : I.card ≤ 14 := by
    have h7 : ({0,(N:ℤ)} : Finset ℤ).card ≤ 2 := Finset.card_le_two
    have h8 : (Finset.Icc (-3:ℤ) 3).card = 7 := by decide
    rw [Finset.card_product, h8]
    omega
  calc X.law.real (tests X z T b r (T*r*m/32) N)ᶜ ≤ X.law.real (⋃ p ∈ I, F p) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ p ∈ I, X.law.real (F p) := measureReal_biUnion_finset_le _ _
    _ ≤ I.card • (2 * ((2+T)^12)⁻¹) := Finset.sum_le_card_nsmul _ _ _ hF
    _ ≤ 28 * ((2+T)^12)⁻¹ := by
        rw [nsmul_eq_mul]
        have h9 : (I.card:ℝ) ≤ 14 := by exact_mod_cast hcard
        have : 0 ≤ 2 * ((2+T)^12)⁻¹ := by positivity
        nlinarith

end TetrominoDeposition.Ages.CellAgesProof
