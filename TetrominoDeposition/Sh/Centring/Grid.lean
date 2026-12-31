/-
Le Chen. P:sh-chord. A short extension grid for a convex centred speed. Book, Chapters 14
and 20.
-/
module

public import TetrominoDeposition.Sh.Centring.Mean
public import TetrominoDeposition.Sh.MarkRanges.Height
public import TetrominoDeposition.Sh.Many.Closure
public import TetrominoDeposition.Cell.ExtensionGridRange
public import TetrominoDeposition.Cell.ExtensionGridSites

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Centring.Extension

open Graphical Cell Cell.Chord

open Cell.ExtensionGrid

variable {g : ℝ → ℝ} {a u S W L η X D : ℝ}

lemma sites (hv : ConvexOn ℝ univ g)
    (hu : |u| < a) (hl : 0 < L) (hs : 0 < S) (hw : 8 ≤ width g a L u S)
    (hD : 0 < D) (hη : 0 < η) (h₁ : η ≤ 1) (hr : η*D ≤ width g a L u S)
    (X : ℝ) :
    ∃ z : ℤ, let y := fun j : ℤ => z+j*⌈width g a L u S/4⌉
      ∀ x : ℤ, ∃ i : ℤ,
        |(i:ℝ)| ≤ (8/η)*(1+|(x:ℝ)-X|/D) ∧
        tiltLoss g a L ((x:ℝ)-y i) u ≤ S := by
  let I := allowed g a L u S
  let C := (sInf I+sSup I)/2
  obtain ⟨z,hz⟩ := rounding hw X C
  refine ⟨z,?_⟩
  intro y x
  obtain ⟨i,hi,hm⟩ := hz x
  refine ⟨i,index_bound hD (by linarith) hη h₁ hr hi,?_⟩
  rw [← loss_iff hv ((abs_nonneg _).trans_lt hu),Slope.allowed_interval hv hu hl hs]
  change sInf I ≤ (x:ℝ)-y i ∧ (x:ℝ)-y i ≤ sSup I
  change |(x:ℝ)-y i-(sInf I+sSup I)/2| ≤ (sSup I-sInf I)/2 at hm
  obtain ⟨h₂,h₃⟩ := abs_le.mp hm
  constructor <;> linarith only [h₂,h₃]

variable {g : ℝ → ℝ} {a u ν L η X : ℝ}

lemma geometry {H K ζ : ℝ} (hv : ConvexOn ℝ univ g)
    (hH : 2040000 ≤ H) (hr : 1/η ≤ periodRatio H) (hη : 0 < η) (h₁ : η ≤ 1)
    (hl : L = η*X) (ht : RangeCutoff g a (periodRatio H) X)
    (h8 : 8*a ≤ tp X 499) (hk : 1 ≤ K) (hz : 0 < ζ) (hz' : ζ ≤ 1)
    (hu : Relevant (powers H K ζ) g a u X 1) :
    let h := powers H K ζ
    let S := heightScale h g a u L 1
    let W := widthScale h g a u
    X^(-(3:ℝ)/1000) ≤ edgeDist a u ∧
    tp X 499 ≤ S ∧ S ≤ tp X 502 ∧
    ∃ z : ℤ, let y := fun j : ℤ => z+j*⌈W L 1/4⌉
      ∀ x : ℤ, ∃ i : ℤ,
        |(i:ℝ)| ≤ (8/η)*(1+|(x:ℝ)-ν*X|/W X 1) ∧
        tiltLoss g a L ((x:ℝ)-y i) u ≤ S := by
  intro h S W
  have ho := range_order hH hk hz hz'
  obtain ⟨hI,hx⟩ := interval ht.time hr hη h₁ hl
  have ha := (abs_nonneg _).trans_lt hu.1
  have h₀ : 204000 ≤ H := by linarith
  have hR : 2 ≤ periodRatio H := by linarith only [ho.ratio]
  have hL := window_time ht.time hR ht.tiny hI
  have h₂ := Real.rpow_le_rpow_of_exponent_le ht.time (rho_exponent (K:=K) (ζ:=ζ) h₀)
  have h₃ := MarkRanges.relevant_distance_of_convex ho.valid hv ht.time hu
  obtain ⟨h₄,h₅⟩ := MarkRanges.numerical_height_of_convex ho.valid (delta_small h₀)
    hv ht.time hu hR ht.tiny hI
  have hs : 0 < S := (tp_pos ht.time 499).trans_le h₄
  have h₆ := Slope.width_lower hv hu.1 (zero_lt_one.trans_le hL) hs
  have hw : 8 ≤ W L 1 := ((le_div_iff₀ ha).mpr (h8.trans h₄)).trans h₆
  have hp := zero_lt_one.trans_le ht.time
  have hd := Slope.scale_width_pos ho.valid hv hu.1 ht.time (le_refl 1)
  have hm := (Slope.envelope_ratios ho.valid hv hu.1 hL (le_refl 1) hx).2.2.1
  rw [show L/X = η by rw [hl,mul_div_cancel_right₀ _ hp.ne']] at hm
  refine ⟨(Real.rpow_le_rpow_of_exponent_le ht.time (by norm_num :
    -(3:ℝ)/1000 ≤ -(1:ℝ)/2000)).trans (h₂.trans h₃),h₄,h₅,?_⟩
  exact sites hv hu.1 (zero_lt_one.trans_le hL) hs hw hd hη h₁
    ((le_div_iff₀ hd).mp hm) (ν*X)

variable {g : ℝ → ℝ} {h : TailParameters} {a u q R A L : ℝ}

lemma expense {k : ℝ} (ho : RangeOrder h q R A)
    (hv : ConvexOn ℝ univ g)
    (hu : |u| < a) (ht : 1 ≤ L) (hk : 1 ≤ k) :
    let S := heightScale h g a u L 1
    0 ≤ pieceBound h g a u L (k*S) S ∧
    pieceBound h g a u L (k*S) S ≤ 1026000*k^(-1+h.ε) := by
  intro S
  have hb := Slope.envelope_controlled ho.valid hv hu ht
  obtain ⟨hs,hr⟩ := root_exists hb (le_refl 1)
  have hs' : 0 < S := zero_lt_one.trans_le hs
  have hp := zero_lt_one.trans_le hk
  have hw : S/(k*S) ≤ 1 := (div_le_one (by positivity)).mpr
    (le_mul_of_one_le_left hs'.le hk)
  have hi : (1+S/(k*S))^(h.τ+h.ε) ≤ 2 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by
      exact le_add_of_nonneg_right (by positivity)) ho.tau).trans ?_
    rw [Real.rpow_one]
    linarith
  have hd : envelope h g a u L S = S := by
    rw [one_mul] at hr
    exact hr.symm
  have ht' : envelope h g a u L (k*S)/(k*S) ≤ k^(-1+h.ε) := by
    have hg := hb.growth S k hs' hk
    rw [hd] at hg
    calc
      _ ≤ k^h.ε*S/(k*S) := div_le_div_of_nonneg_right hg (by positivity)
      _ = _ := by rw [Real.rpow_add hp,Real.rpow_neg_one]; field_simp
  have hg : 0 < envelope h g a u L (k*S) :=
    zero_lt_one.trans_le (hb.lower (k*S) (by positivity))
  unfold pieceBound
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ 513000*k^(-1+h.ε)*2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left ht' (by norm_num)) hi
        (by positivity) (by positivity)
    _ = _ := by ring

/-- One deterministic grid, with a prescribed-path failure estimate at each site. -/
theorem grid.{v} :
  ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∀ᶠ H : ℕ in atTop,
      let q := momentOrder H
      ∀ (μ : Measure Mark) [IsProbabilityMeasure μ], 0 < chordClock μ →
        ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts) (M : Ω → Marks), Inputs μ P N M →
          ∀ o : ℝ, let g := centred (velocity P N M) o
          ∀ a κ c : ℝ, 0 < a → 0 < c → κ < chordClock μ → Margin g a κ c →
            ∀ᶠ X : ℝ in atTop, ∀ T s : Time, (T:ℝ) = X → (s:ℝ) = η*X →
              ∀ K ζ : ℝ, 1 ≤ K → 0 < ζ → ζ ≤ 1 →
                let h := powers H K ζ
                K ∈ markUsable P N M o h a q →
                ∀ u ν : ℝ, Relevant h g a u T 1 → (∀ w, g u+ν*(w-u) ≤ g w) →
                  let S := heightScale h g a u s 1
                  let W := widthScale h g a u
                  ∃ z : ℤ, let y := fun j : ℤ => z+j*⌈W s 1/4⌉
                    ∀ x : ℤ, ∃ i : ℤ,
                      |(i:ℝ)| ≤ (8/η)*(1+|(x:ℝ)-ν*T|/W T 1) ∧
                      tiltLoss g a s ((x:ℝ)-y i) u ≤ S ∧
                      ∀ k : ℝ, 1 ≤ k → k ≤ X^((3:ℝ)/1000) →
                        let D := tiltMissed N M o 0 s x (y i)
                          (bestValue g a s ((x:ℝ)-y i) - 54*(k*S))
                        NullMeasurableSet D P ∧
                          P.real D ≤ 4000*(1026000*k^(-1+h.ε))^q + X^(-10*q) := by
  intro η hη h₁
  filter_upwards [ExtensionGrid.period η] with H hH
  intro q μ _ hμ Ω _ P _ N M hm o g a κ c ha hc hκ hmargin
  have h₀ : 204000 ≤ (H:ℝ) := by linarith only [hH.1]
  have hq : 8 ≤ q := (moment_large (K:=1) (ζ:=1) h₀).1
  have hv : ConvexOn ℝ univ g := Track.convex (speed_convex hm .output) o
  have prescribed := (markPrescribedAndMany.{v} slopeInterval Speed.comparison).1
  filter_upwards [ExtensionGrid.cutoff g a (periodRatio H) hη,
    prescribed μ hμ Ω P N M hm o a κ c q ha hc hq hκ hmargin] with X ht hP
  intro T s hT hs K ζ hk hz hz' h hu u ν hw _ S W
  subst X
  have ho := range_order hH.1 hk hz hz'
  obtain ⟨hρ,hl,hh,z,hy⟩ := geometry (ν:=ν) hv hH.1 hH.2 hη h₁
    hs ht.1 ht.2.2 hk hz hz' hw
  obtain ⟨h₄,h₅,h₆⟩ := short_time ht.1.time ht.2.1 h₁ hs
  refine ⟨z,?_⟩
  intro y x
  obtain ⟨i,hi,hi'⟩ := hy x
  refine ⟨i,hi,hi',?_⟩
  intro k h₇ h₈ D
  obtain ⟨h₉,h₁₀,h₁₁,h₁₂,h₁₃⟩ := prescribed_range ht.1.time hl hh h₇ h₈
  obtain ⟨hd,hb⟩ := hP h ho.valid ho.tau ho.piece hu 0 s u (k*S) S hw.1
    hρ h₄ h₅ h₉ h₁₀ h₁₁ h₁₂ h₁₃ x (y i) hi'
  obtain ⟨hn,hb'⟩ := expense ho hv hw.1 h₆ h₇
  refine ⟨hd,hb.trans ?_⟩
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hn hb' (by linarith only [hq] : 0 ≤ q)) (by norm_num)) _

end TetrominoDeposition.Sh.Link.Centring.Extension
