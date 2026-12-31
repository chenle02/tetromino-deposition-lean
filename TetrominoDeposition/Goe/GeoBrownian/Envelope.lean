/- Le Chen. A two-sided strip at one lattice endpoint, in n units. -/
module

public import TetrominoDeposition.Goe.GeoBrownian.Laws
public import TetrominoDeposition.Goe.GeoEstimateTarget

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
namespace TetrominoDeposition.Goe.Geo.Tilt

variable {c C u : ℝ} {n L : ℕ} {w : Weights}

def pos (n : ℕ) (i : ℤ) := site n 0 i

lemma pos_eq (n : ℕ) (i : ℤ) : pos n i = i / width n := by simp [pos,site,width]

def base (n L : ℕ) (rev : Bool) (w : Weights) (x k : ℤ) :=
  if rev then scaled n w L x (k + ray L) else scaled n w L k (x + ray L)

def Envelope (a D u : ℝ) (n L : ℕ) (rev : Bool) (w : Weights) (x : ℤ) : Prop :=
  - (D * u) ≤ base n L rev w x x ∧ ∀ k ∈ window L rev x,
    base n L rev w x k ≤ D*u - a * (pos n x - pos n k)^2

private lemma exact_quadratic (hL : 1 ≤ L) (hn : L ≤ n) (hr : 3 * (ray L : ℝ) = L)
    (x k : ℤ) :
    24/81 * (pos n x - pos n k)^2 ≤
      offset k L (x + ray L) ^ 2 * (L:ℝ)^(1/3:ℝ) / height n := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast hL
  have nn : 0 < n := hL.trans hn
  have hh := height_pos nn
  have ht := width_pos nn
  have el : ((L:ℝ)^(2/3:ℝ))^2 = L * (L:ℝ)^(1/3:ℝ) := by
    rw [← Real.rpow_mul_natCast hl.le, show (2/3:ℝ)*(↑(2:ℕ):ℝ) = 1 + 1/3 by norm_num,
      Real.rpow_add hl, Real.rpow_one]
  have ew : 81 * width n ^ 2 = 24 * n * height n := by
    rw [← height_cube]
    nlinarith only [congrArg (fun z : ℝ => z^2) (units n)]
  rw [pos_eq,pos_eq,← sub_div,offset,Int.cast_add,show (x:ℝ)+ray L-k-L/3 = x-k by linarith]
  rw [div_pow, div_pow,el]
  have he : 0 < (L:ℝ)^(1/3:ℝ) := by positivity
  field_simp
  have e := mul_le_mul_of_nonneg_right
    (show (L:ℝ) ≤ n by exact_mod_cast hn) (show 0 ≤ 24 * height n by positivity)
  nlinarith only [ew,e]

private lemma apply_strip (hc : 0 < c) (hC : 0 < C) (hu : 1 ≤ u)
    (hL : 1 ≤ L) (hn : L ≤ n) (hr : 3 * (ray L : ℝ) = L) (x k : ℤ)
    (hs : InStrip c C u w k 0 L (x + ray L)) :
    (x = k → -(C / sigma * u) ≤ scaled n w L k (x + ray L)) ∧
    scaled n w L k (x + ray L) ≤ C / sigma * u - c * (24/81) * (pos n x - pos n k)^2 := by
  have hh := height_pos (show 0 < n from hL.trans hn)
  have hσ := sigma_pos
  have ht : C*u*(L:ℝ)^(1/3:ℝ) / height n ≤ C / sigma * u := by
    rw [div_le_iff₀ hh,height]
    have hU : 0 ≤ u := by linarith
    calc
      _ ≤ C*u*(n:ℝ)^(1/3:ℝ) := by gcongr
      _ = _ := by field_simp
  change (_ → _ ≤ centred w k 0 L (x+ray L) / height n) ∧
    centred w k 0 L (x+ray L) / height n ≤ _
  constructor
  · rintro rfl
    have e : offset x L (x + ray L) = 0 := by
      rw [offset,Int.cast_add,show (x:ℝ)+ray L-x-L/3 = 0 by linarith,zero_div]
    refine le_trans ?_ (div_le_div_of_nonneg_right hs.1 hh.le)
    simpa [e,neg_div] using neg_le_neg ht
  · refine le_trans (div_le_div_of_nonneg_right hs.2 hh.le) ?_
    refine le_trans (le_of_eq ?_) (sub_le_sub ht (mul_le_mul_of_nonneg_left (exact_quadratic hL hn hr x k) hc.le) |>.trans_eq (by ring))
    ring

theorem envelopes (strip : LatticeStrip) :
    ∃ a D C : ℝ, 0 < a ∧ 0 < D ∧ 0 < C ∧
      ∀ {T : Type} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ]
        {w : T → Weights}, FairWeights μ w → ∀ {n L : ℕ}, 1 ≤ L → L ≤ n →
        3 * (ray L:ℝ) = L → ∀ (rev : Bool) (x : ℤ) (u : ℝ), 1 ≤ u →
        μ {t | ¬ Envelope a D u n L rev (w t) x} ≤ ENNReal.ofReal (C * Real.exp (-u)) := by
  obtain ⟨c,C,hc,hC,h⟩ := strip
  have := sigma_pos
  refine ⟨c*(24/81),C/sigma,C,by positivity,by positivity,hC,?_⟩
  intro T _ μ _ w hw n L hL hn hr rev x u hu
  have e (i : ℤ) : (i:ℝ) ∈ Icc (i:ℝ) (i+(L:ℝ)^(2/3:ℝ)) :=
    ⟨le_rfl,le_add_of_nonneg_right (by positivity)⟩
  cases rev
  · refine le_trans (measure_mono ?_) (h T μ w hw 0 (x+ray L) L u hL hu).1
    intro t ht hs
    apply ht
    have hs' (k : ℤ) (hk : k ∈ window L false x) :=
      apply_strip hc hC hu hL hn hr x k
        (hs k _ (by simp [window] at hk; unfold Reach; omega) (e _))
    exact ⟨(hs' x (self_window ..)).1 rfl, fun k hk => (hs' k hk).2⟩
  · refine le_trans (measure_mono ?_) (h T μ w hw 0 x L u hL hu).2
    intro t ht hs
    apply ht
    have hs' (k : ℤ) (hk : k ∈ window L true x) :=
      apply_strip hc hC hu hL hn hr k x
        (hs _ (k+ray L) (by simp [window] at hk; unfold Reach; omega) (e _))
    refine ⟨(hs' x (self_window ..)).1 rfl, fun k hk => ?_⟩
    rw [sub_sq_comm]
    exact (hs' k hk).2

end TetrominoDeposition.Goe.Geo.Tilt
