/-
Le Chen. T:sh-order, I10e. P:sh-bar-count III.3. Book, Chapter 20. Sum over the positive
and negative velocity bands. Adapted from Shells.Costs.ConeBands. For the interval argument
see Chapter 16, P:tt-cost.
-/
module

public import TetrominoDeposition.Sh.UprightSlabCostsProofBandLower
public import TetrominoDeposition.Sh.UprightSlabCostsProofBandUpper
public import TetrominoDeposition.Shells.Costs.ConeBands

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Slab

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)

open Shells.Costs (choose_band band_sum union_sum phi_abs)
open Shells.Dual (phi)

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {f : Ω → AxisZ} {S : Scales} {v : ℝ → ℝ}

theorem cone_lower (h : Dual.Standing S v) (hT : Tilt P f S v)
    (hj : Short P f S.B (v 0))
    {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    ∃ C c ν M₀ r₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ν ∧ 1 ≤ M₀ ∧ S.t₀ ≤ r₀ ∧
      ∀ ρ M L e z : ℝ, r₀ ≤ ρ → M₀ ≤ M → M*ρ ≤ L →
        P.real {w | ¬ ∀ (a b : Layer) (p : History), IsLayer none a → IsLayer none b →
          e ≤ time a → time a ≤ e+L → L ≤ time b-time a → time b-time a ≤ 2*L →
          p.Across (f w) none a b →
          (|(p.start:ℝ)-z| ≤ D*S.B L^2 ∨ |(p.finish:ℝ)-z| ≤ D*S.B L^2) →
          |(p.displacement:ℝ)| ≤ 2*S.u ρ*(time b-time a) →
          (1-ε)*((time b-time a)*phi v (p.displacement/(time b-time a)))-C*M*S.B L ≤
            cost (v 0) p} ≤ C*Real.exp (-(c*M^ν)) := by
  classical
  obtain ⟨c₀,r₁,hc₀,hr₁,hband⟩ := choose_band h
  let ξ := ε*c₀
  have hξ : 0 < ξ := by positivity
  obtain ⟨C,c,ν,M₀,r₀,hC,hc,hν,hM₀,hr₀,hlow⟩ := band_lower h hT hj (Q := D+8) (ξ := ξ)
    (by positivity) hξ
  obtain ⟨A,hA,hsum⟩ := band_sum hc hν
  refine ⟨max (C*A) ξ,c,ν,M₀,max r₀ r₁,by positivity,hc,hν,hM₀,
    hr₀.trans (le_max_left _ _),?_⟩
  intro ρ M L e z hρ hM hL
  have hρ₀ := (le_max_left _ _).trans hρ
  have hρ₁ := (le_max_right _ _).trans hρ
  have hρp : 0 < ρ := h.t₀_pos.trans_le (hr₀.trans hρ₀)
  have hM₁ : 1 ≤ M := hM₀.trans hM
  have hMp : 0 < M := by linarith only [hM₁]
  have hLp : 0 < L := (mul_pos hMp hρp).trans_le hL
  let m : ℕ → ℝ := fun i => M*2^i
  have hmM : ∀ i, M ≤ m i := fun i =>
    le_mul_of_one_le_right hMp.le (one_le_pow₀ (by norm_num))
  have hmp : ∀ i, 0 < m i := fun i => hMp.trans_le (hmM i)
  let bad : ℕ → Set Ω := fun i => {w | ¬ ∀ (a b : Layer) (p : History),
    IsLayer none a → IsLayer none b →
    e ≤ time a → time a ≤ e+m i*(L/m i) → m i*(L/m i) ≤ time b-time a →
    time b-time a ≤ 2*(m i*(L/m i)) → p.Across (f w) none a b →
    |(p.start:ℝ)-z| ≤ (D+8)*m i*S.B (L/m i)^2 → |(p.displacement:ℝ)| ≤ (D+8)*m i*S.B (L/m i)^2 →
    (time b-time a)*phi v (p.displacement/(time b-time a))-ξ*m i*S.B (L/m i) ≤ cost (v 0) p}
  let E : ℕ → Set Ω := fun i => if ρ ≤ L/m i then bad i else ∅
  have hE : ∀ i, P.real (E i) ≤ C*Real.exp (-(c*(M*2^i)^ν)) := fun i => by
    simp only [E]
    split_ifs with hi
    · exact hlow (m i) (L/m i) e z (hM.trans (hmM i)) (hρ₀.trans hi)
    · rw [measureReal_empty]; positivity
  obtain ⟨hs₁,hs₂⟩ := hsum M hM₁
  have incl : {w | ¬ ∀ (a b : Layer) (p : History), IsLayer none a → IsLayer none b →
      e ≤ time a → time a ≤ e+L → L ≤ time b-time a → time b-time a ≤ 2*L →
      p.Across (f w) none a b →
      (|(p.start:ℝ)-z| ≤ D*S.B L^2 ∨ |(p.finish:ℝ)-z| ≤ D*S.B L^2) →
      |(p.displacement:ℝ)| ≤ 2*S.u ρ*(time b-time a) →
      (1-ε)*((time b-time a)*phi v (p.displacement/(time b-time a)))-max (C*A) ξ*M*S.B L ≤
        cost (v 0) p} ⊆ ⋃ i, E i := by
    intro w hw
    by_contra hn
    refine hw fun a b p ha hb t₁ t₂ t₃ t₄ hp hx hd => ?_
    set t := time b-time a
    have ht : 0 < t := hLp.trans_le t₃
    let q := |(p.displacement:ℝ)/t|
    have hqe : q = |(p.displacement:ℝ)|/t := by simp only [q]; rw [abs_div,abs_of_pos ht]
    have hq : q ≤ 2*S.u ρ := by rw [hqe,div_le_iff₀ ht]; exact hd
    obtain ⟨hbd,i,hi₁,hi₂,hi₃⟩ := hband ρ M L q hρ₁ hM₁ hL (abs_nonneg _) hq
    have hr : 0 < L/m i := div_pos hLp (hmp i)
    have hmL : m i*(L/m i) = L := by have := (hmp i).ne'; field_simp
    have hWr : 0 < S.B (L/m i)^2 := pow_pos (h.B_pos hr) 2
    have hWL : S.B L^2 ≤ m i*S.B (L/m i)^2 := by
      have := h.physical.upperWidth (hr₀.trans (hρ₀.trans hi₁))
        (div_le_self hLp.le (hM₁.trans (hmM i)))
      rwa [show L/(L/m i) = m i by have := (hmp i).ne'; field_simp] at this
    have hdis : |(p.displacement:ℝ)| ≤ 8*m i*S.B (L/m i)^2 := by
      have h₁ : |(p.displacement:ℝ)| = q*t := by rw [hqe]; field_simp
      rw [h₁]
      have hu₀ : 0 ≤ S.u (L/m i) := by rw [Dual.u_eq]; positivity
      calc q*t ≤ 4*S.u (L/m i)*(2*L) := mul_le_mul hi₂ t₄ ht.le (by positivity)
        _ = 8*(S.B (L/m i)^2/(L/m i))*(m i*(L/m i)) := by rw [hmL,Dual.u_eq]; ring
        _ = _ := by field_simp
    have hDW := mul_le_mul_of_nonneg_left hWL hD.le
    have hmW : 0 < m i*S.B (L/m i)^2 := mul_pos (hmp i) hWr
    have hst : |(p.start:ℝ)-z| ≤ (D+8)*m i*S.B (L/m i)^2 := by
      rcases hx with hx | hx
      · linarith only [hx,hDW,hmW]
      · have e₁ : (p.start:ℝ)-z = (p.finish-z)-p.displacement := by
          simp only [History.displacement]; push_cast; ring
        rw [e₁]
        exact (abs_sub _ _).trans (by linarith only [hx,hDW,hdis])
    have g : w ∉ E i := fun hh => hn (mem_iUnion.mpr ⟨i,hh⟩)
    simp only [E,ite_eq_left (show ρ ≤ L/m i from hi₁)] at g
    have g := not_not.mp g a b p ha hb t₁ (by rwa [hmL]) (by rwa [hmL]) (by rwa [hmL]) hp hst
      (hdis.trans (by have := mul_pos hD hmW; linarith only [this]))
    have hφ : 0 ≤ phi v q := Dual.phi_nonneg hbd
    have hqφ : phi v (p.displacement/t) = phi v q := (phi_abs h _).symm
    change t*phi v (p.displacement/t)-_ ≤ _ at g
    rw [hqφ] at g ⊢
    have h₁ : ξ*m i*S.B (L/m i) ≤ ε*(t*phi v q)+ξ*M*S.B L := by
      have h₂ := mul_le_mul_of_nonneg_left hi₃ hξ.le
      have h₃ : ξ*(L*phi v q/c₀) = ε*(L*phi v q) := by simp only [ξ]; field_simp
      have h₄ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right t₃ hφ) hε.le
      have h₅ : ξ*(m i*S.B (L/m i)) ≤ ξ*(L*phi v q/c₀+M*S.B L) := h₂
      linarith only [h₅,h₃,h₄]
    have h₂ : ξ*M*S.B L ≤ max (C*A) ξ*M*S.B L := by
      have := h.B_pos hLp
      gcongr
      exact le_max_right _ _
    linarith only [g,h₁,h₂]
  calc _ ≤ P.real (⋃ i, E i) := measureReal_mono incl (measure_ne_top _ _)
    _ ≤ ∑' i : ℕ, C*Real.exp (-(c*(M*2^i)^ν)) :=
        union_sum (hs₁.mul_left C) (fun _ => by positivity) hE
    _ = C*∑' i : ℕ, Real.exp (-(c*(M*2^i)^ν)) := tsum_mul_left
    _ ≤ C*(A*Real.exp (-(c*M^ν))) := mul_le_mul_of_nonneg_left hs₂ hC.le
    _ = C*A*Real.exp (-(c*M^ν)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

theorem cone_upper (hw : World P f) (paths : UprightPaths.{u}) (h : Dual.Standing S v)
    (hbins : PrescribedBins.{u} S v) (hj : Short P f S.B (v 0))
    {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    ∃ C c ν M₀ r₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ν ∧ 1 ≤ M₀ ∧ S.t₀ ≤ r₀ ∧
      ∀ ρ M L e z : ℝ, r₀ ≤ ρ → M₀ ≤ M → M*ρ ≤ L →
        P.real {w | ¬ ∀ (a b : Layer) (x y : ℤ), IsLayer none a → IsLayer none b →
          e ≤ time a → time a ≤ e+L → L ≤ time b-time a → time b-time a ≤ 2*L →
          (|(x:ℝ)-z| ≤ D*S.B L^2 ∨ |(y:ℝ)-z| ≤ D*S.B L^2) →
          |(y:ℝ)-x| ≤ 2*S.u ρ*(time b-time a) →
          Reach (f w) (v 0) a b x y
            ((1+ε)*((time b-time a)*phi v (((y:ℝ)-x)/(time b-time a)))+C*M*S.B L)} ≤
              C*Real.exp (-(c*M^ν)) := by
  classical
  obtain ⟨c₀,r₁,hc₀,hr₁,hband⟩ := choose_band h
  let ξ := ε*c₀
  have hξ : 0 < ξ := by positivity
  obtain ⟨C,c,ν,M₀,r₀,hC,hc,hν,hM₀,hr₀,hup⟩ := band_upper hw paths h hbins hj
    (Q := D+8) (ξ := ξ) (by positivity) hξ
  obtain ⟨A,hA,hsum⟩ := band_sum hc hν
  refine ⟨max (C*A) ξ,c,ν,M₀,max r₀ r₁,by positivity,hc,hν,hM₀,
    hr₀.trans (le_max_left _ _),?_⟩
  intro ρ M L e z hρ hM hL
  have hρ₀ := (le_max_left _ _).trans hρ
  have hρ₁ := (le_max_right _ _).trans hρ
  have hρp : 0 < ρ := h.t₀_pos.trans_le (hr₀.trans hρ₀)
  have hM₁ : 1 ≤ M := hM₀.trans hM
  have hMp : 0 < M := by linarith only [hM₁]
  have hLp : 0 < L := (mul_pos hMp hρp).trans_le hL
  let m : ℕ → ℝ := fun i => M*2^i
  have hmM : ∀ i, M ≤ m i := fun i =>
    le_mul_of_one_le_right hMp.le (one_le_pow₀ (by norm_num))
  have hmp : ∀ i, 0 < m i := fun i => hMp.trans_le (hmM i)
  let bad : ℕ → Set Ω := fun i => {w | ¬ ∀ (a b : Layer) (x y : ℤ),
    IsLayer none a → IsLayer none b →
    e ≤ time a → time a ≤ e+m i*(L/m i) → m i*(L/m i) ≤ time b-time a →
    time b-time a ≤ 2*(m i*(L/m i)) →
    |(x:ℝ)-z| ≤ (D+8)*m i*S.B (L/m i)^2 → |(y:ℝ)-x| ≤ (D+8)*m i*S.B (L/m i)^2 →
    Reach (f w) (v 0) a b x y ((time b-time a)*phi v (((y:ℝ)-x)/(time b-time a))+
      ξ*m i*S.B (L/m i))}
  let E : ℕ → Set Ω := fun i => if ρ ≤ L/m i then bad i else ∅
  have hE : ∀ i, P.real (E i) ≤ C*Real.exp (-(c*(M*2^i)^ν)) := fun i => by
    simp only [E]
    split_ifs with hi
    · exact hup (m i) (L/m i) e z (hM.trans (hmM i)) (hρ₀.trans hi)
    · rw [measureReal_empty]; positivity
  obtain ⟨hs₁,hs₂⟩ := hsum M hM₁
  have incl : {w | ¬ ∀ (a b : Layer) (x y : ℤ), IsLayer none a → IsLayer none b →
      e ≤ time a → time a ≤ e+L → L ≤ time b-time a → time b-time a ≤ 2*L →
      (|(x:ℝ)-z| ≤ D*S.B L^2 ∨ |(y:ℝ)-z| ≤ D*S.B L^2) →
      |(y:ℝ)-x| ≤ 2*S.u ρ*(time b-time a) →
      Reach (f w) (v 0) a b x y
        ((1+ε)*((time b-time a)*phi v (((y:ℝ)-x)/(time b-time a)))+max (C*A) ξ*M*S.B L)} ⊆
      ⋃ i, E i := by
    intro w hw
    by_contra hn
    refine hw fun a b x y ha hb t₁ t₂ t₃ t₄ hx hd => ?_
    set t := time b-time a
    have ht : 0 < t := hLp.trans_le t₃
    let q := |((y:ℝ)-x)/t|
    have hqe : q = |(y:ℝ)-x|/t := by simp only [q]; rw [abs_div,abs_of_pos ht]
    have hq : q ≤ 2*S.u ρ := by rw [hqe,div_le_iff₀ ht]; exact hd
    obtain ⟨hbd,i,hi₁,hi₂,hi₃⟩ := hband ρ M L q hρ₁ hM₁ hL (abs_nonneg _) hq
    have hr : 0 < L/m i := div_pos hLp (hmp i)
    have hmL : m i*(L/m i) = L := by have := (hmp i).ne'; field_simp
    have hWr : 0 < S.B (L/m i)^2 := pow_pos (h.B_pos hr) 2
    have hWL : S.B L^2 ≤ m i*S.B (L/m i)^2 := by
      have := h.physical.upperWidth (hr₀.trans (hρ₀.trans hi₁))
        (div_le_self hLp.le (hM₁.trans (hmM i)))
      rwa [show L/(L/m i) = m i by have := (hmp i).ne'; field_simp] at this
    have hdis : |(y:ℝ)-x| ≤ 8*m i*S.B (L/m i)^2 := by
      have h₁ : |(y:ℝ)-x| = q*t := by rw [hqe]; field_simp
      rw [h₁]
      have hu₀ : 0 ≤ S.u (L/m i) := by rw [Dual.u_eq]; positivity
      calc q*t ≤ 4*S.u (L/m i)*(2*L) := mul_le_mul hi₂ t₄ ht.le (by positivity)
        _ = 8*(S.B (L/m i)^2/(L/m i))*(m i*(L/m i)) := by rw [hmL,Dual.u_eq]; ring
        _ = _ := by field_simp
    have hDW := mul_le_mul_of_nonneg_left hWL hD.le
    have hmW : 0 < m i*S.B (L/m i)^2 := mul_pos (hmp i) hWr
    have hst : |(x:ℝ)-z| ≤ (D+8)*m i*S.B (L/m i)^2 := by
      rcases hx with hx | hx
      · linarith only [hx,hDW,hmW]
      · have e₁ : (x:ℝ)-z = (y-z)-(y-x) := by ring
        rw [e₁]
        exact (abs_sub _ _).trans (by linarith only [hx,hDW,hdis])
    have g : w ∉ E i := fun hh => hn (mem_iUnion.mpr ⟨i,hh⟩)
    simp only [E,ite_eq_left (show ρ ≤ L/m i from hi₁)] at g
    obtain ⟨o,ho,ho₁,ho₂,ho₃⟩ := not_not.mp g a b x y ha hb t₁ (by rwa [hmL]) (by rwa [hmL])
      (by rwa [hmL]) hst (hdis.trans (by have := mul_pos hD hmW; linarith only [this]))
    refine ⟨o,ho,ho₁,ho₂,ho₃.trans ?_⟩
    have hφ : 0 ≤ phi v q := Dual.phi_nonneg hbd
    have hqφ : phi v (((y:ℝ)-x)/t) = phi v q := (phi_abs h _).symm
    change t*phi v (((y:ℝ)-x)/t)+_ ≤ _
    rw [hqφ]
    have h₁ : ξ*m i*S.B (L/m i) ≤ ε*(t*phi v q)+ξ*M*S.B L := by
      have h₂ := mul_le_mul_of_nonneg_left hi₃ hξ.le
      have h₃ : ξ*(L*phi v q/c₀) = ε*(L*phi v q) := by simp only [ξ]; field_simp
      have h₄ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right t₃ hφ) hε.le
      have h₅ : ξ*(m i*S.B (L/m i)) ≤ ξ*(L*phi v q/c₀+M*S.B L) := h₂
      linarith only [h₅,h₃,h₄]
    have h₂ : ξ*M*S.B L ≤ max (C*A) ξ*M*S.B L := by
      have := h.B_pos hLp
      gcongr
      exact le_max_right _ _
    linarith only [h₁,h₂]
  calc _ ≤ P.real (⋃ i, E i) := measureReal_mono incl (measure_ne_top _ _)
    _ ≤ ∑' i : ℕ, C*Real.exp (-(c*(M*2^i)^ν)) :=
        union_sum (hs₁.mul_left C) (fun _ => by positivity) hE
    _ = C*∑' i : ℕ, Real.exp (-(c*(M*2^i)^ν)) := tsum_mul_left
    _ ≤ C*(A*Real.exp (-(c*M^ν))) := mul_le_mul_of_nonneg_left hs₂ hC.le
    _ = C*A*Real.exp (-(c*M^ν)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

end TetrominoDeposition.Sh.Upright.Slab
