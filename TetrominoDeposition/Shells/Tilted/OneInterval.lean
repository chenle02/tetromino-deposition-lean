/-
Le Chen. The score of one interval over all starts in a wide bin, against the two maxima
from one site at the tilts p ± λ over a longer interval. Book, Chapter 16 (E:tt-mgf-mean, the
probable part).
-/
module

public import TetrominoDeposition.Shells.Tilted.StartTail
public import TetrominoDeposition.Shells.Tilted.UniformJoin
public import TetrominoDeposition.Shells.Tilted.Cut
public import TetrominoDeposition.Shells.Tilted.Upper

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Shells.Tilted

open Cell (AxisZ)
open Graphical (Counts Time)
open Variables (Scales)
open Diameter

universe u

/-- Join a connection before the interval to a path of the interval. -/
lemma extend_back {X : AxisZ} (h : Cutting X) {a x t w K : ℝ} {z : ℤ} {q : History}
    (hc : Connected X w (before (a-x)) (before a) z q.start K) (hq : panel a t X q) :
    ∃ q' : History, panel (a-x) (x+t) X q' ∧ q'.start = z ∧ q'.finish = q.finish ∧
      q'.cost w ≤ K+q.cost w := by
  obtain ⟨p,hp,hs,hf,hK⟩ := hc
  obtain ⟨hw,hg⟩ := splice_two h hp hq hf
  have hp' : panel (a-x) x X p := by
    change p.Across X none (before (a-x)) (before (a-x+x))
    rwa [sub_add_cancel]
  have hw' : panel (a-x) (x+t) X (p.join q) := by
    change (p.join q).Across X none (before (a-x)) (before (a-x+(x+t)))
    rwa [show a-x+(x+t) = a+t by ring]
  refine ⟨_,hw',hs,hg,?_⟩
  rw [cost_panel hw',splice_join_reward]
  rw [cost_panel hp'] at hK
  rw [cost_panel hq]
  push_cast
  linarith

/-- The scale is above any level at all large durations. -/
lemma large_scale {S : Scales} {v : ℝ → ℝ} (hS : S.Physical v) (Y : ℝ) :
    ∃ T : ℝ, S.t₀ ≤ T ∧ ∀ r, T ≤ r → Y ≤ S.B r := by
  have h₀ := hS.pos _ hS.t₀_pos
  obtain ⟨K,hK,h⟩ := short_scale hS (A := max 1 (Y/S.B S.t₀)) (le_max_left _ _)
  refine ⟨K*S.t₀,le_mul_of_one_le_left hS.t₀_pos.le hK,fun r hr => ?_⟩
  refine le_trans ?_ (h S.t₀ r le_rfl hr)
  rw [← div_le_iff₀ h₀]
  exact le_max_right _ _

/-- On the event that z₀ reaches every start of the bin at cost at most C h B, a high score of
one interval gives a high score from z₀ at one of the tilts p ± λ. -/
lemma over_start {X : AxisZ} (hX : Cutting X) {w p lam P₀ C B m g l r a z b₀ : ℝ} {z₀ : ℤ}
    (hB : 1 ≤ B) (hm : 0 < m) (hg : 1 ≤ g) (hp : |p| ≤ P₀) (hl₀ : 0 ≤ lam) (hl₁ : lam ≤ 1)
    (hz : |(z₀:ℝ)-z| ≤ 1) {U : ℝ} (hU : U ≤ g*B^2)
    (hc : ∀ y : ℤ, (y:ℝ) ∈ Ico z (z+g*B^2) →
      Connected X w (before (a-g*r)) (before a) z₀ y (C*g*B))
    (h : Over w (p/B) (lam/B) (m*B) U a (l*r) z b₀ X) :
    ∃ σ : ℝ, (σ = lam ∨ σ = -lam) ∧ ∃ q : History, panel (a-g*r) ((g+l)*r) X q ∧ q.start = z₀ ∧
      B*(m*b₀-(2*(P₀+1)+C)*g) < (p+σ)/B*q.displacement-q.cost w := by
  obtain ⟨q,hq,hs,hu⟩ := h
  have hB₀ : 0 < B := by linarith
  have hs' : (q.start:ℝ) ∈ Ico z (z+g*B^2) := ⟨hs.1,hs.2.trans_le (by linarith)⟩
  obtain ⟨q',h₁,h₂,h₃,h₄⟩ := extend_back hX (hc _ hs') hq
  rw [show g*r+l*r = (g+l)*r by ring] at h₁
  rw [lt_div_iff₀ (by positivity)] at hu
  have hP : 0 ≤ P₀ := (abs_nonneg p).trans hp
  have hd : |(q.start:ℝ)-z₀| ≤ 2*g*B^2 := by
    have hB₂ : 1 ≤ g*B^2 := by nlinarith
    obtain ⟨a₁,a₂⟩ := abs_le.mp hz
    rw [abs_le]
    constructor <;> linarith [hs'.1,hs'.2]
  have key : ∀ σ : ℝ, |σ| ≤ 1 → σ*q.displacement = lam*|(q.displacement:ℝ)| →
      B*(m*b₀-(2*(P₀+1)+C)*g) < (p+σ)/B*q'.displacement-q'.cost w := by
    intro σ hσ he
    have e₁ : (q'.displacement:ℝ) = q.displacement+((q.start:ℝ)-z₀) := by
      rw [History.displacement,History.displacement,h₂,h₃]
      push_cast
      ring
    have e₂ : (p+σ)/B*(q'.displacement:ℝ) = p/B*q.displacement+lam/B*|(q.displacement:ℝ)|+
        (p+σ)/B*((q.start:ℝ)-z₀) := by
      rw [e₁]
      have : (p+σ)/B*(q.displacement:ℝ) = p/B*q.displacement+(σ*q.displacement)/B := by ring
      rw [mul_add,this,he]
      ring
    have h₅ : |(p+σ)/B*((q.start:ℝ)-z₀)| ≤ 2*(P₀+1)*g*B := by
      rw [abs_mul,abs_div,abs_of_pos hB₀]
      have h₆ : |p+σ| ≤ P₀+1 := (abs_add_le _ _).trans (add_le_add hp hσ)
      calc _ ≤ (P₀+1)/B*(2*g*B^2) := mul_le_mul (div_le_div_of_nonneg_right h₆ hB₀.le) hd
            (abs_nonneg _) (by positivity)
        _ = _ := by field_simp
    have h₆ := (abs_le.mp h₅).1
    rw [e₂]
    linarith
  rcases le_total 0 (q.displacement:ℝ) with hn | hn
  · exact ⟨lam,.inl rfl,q',h₁,h₂,key lam (by rwa [abs_of_nonneg hl₀]) (by rw [abs_of_nonneg hn])⟩
  · exact ⟨-lam,.inr rfl,q',h₁,h₂,key (-lam) (by rwa [abs_neg,abs_of_nonneg hl₀])
      (by rw [abs_of_nonpos hn]; ring)⟩

theorem interval_over {α : unitInterval} (hα : 0 < (α:ℝ)) {S : Scales} {v : ℝ → ℝ}
    {C c ν r₁ : ℝ}
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {M : Ω → Cell.Bits} (hm : MarkedClocks α P N M)
    (hj : LongJoinWith 2 C c ν r₁ (P.prod P)
      (Prod.map (Cell.stored N M) (Cell.stored N M)) S.B (v 0))
    {m g l : ℕ} (hg : 1 ≤ g) (hgl : g+l = m) {p lam P₀ U : ℝ} (hp : |p| ≤ P₀) (hl₀ : 0 ≤ lam)
    (hl₁ : lam ≤ 1) {r : Time} (hr : r₁ ≤ r) (hB : 1 ≤ S.B r) (hU : U ≤ g*S.B r^2) (a z b₀ : ℝ) :
    (P.prod P).real {w | Over (v 0) (p/S.B r) (lam/S.B r) (m*S.B r) U a (l*r) z b₀
      (Prod.map (Cell.stored N M) (Cell.stored N M) w)} ≤
        g*(C*Real.exp (-(c*(g:ℝ)^ν))) +
        (P.real {ω | S.B r*(m*b₀-(2*(P₀+1)+C)*g) < excess N M v ((p+lam)/S.B r) (m*r) ω} +
        P.real {ω | S.B r*(m*b₀-(2*(P₀+1)+C)*g) < excess N M v ((p-lam)/S.B r) (m*r) ω}) := by
  set f := Prod.map (Cell.stored N M) (Cell.stored N M)
  have hg' : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hgl' : (g:ℝ)+l = m := by exact_mod_cast hgl
  have hB₀ : 0 < S.B r := by linarith
  let W := S.B r^2
  have hW₁ : 1 ≤ W := one_le_pow₀ hB
  have hW : 0 < W := by linarith
  let z₀ := ⌊z⌋
  have hz : |(z₀:ℝ)-z| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le z,Int.lt_floor_add_one z]
  let J : ℕ → Set (Ω × Ω) := fun j => {w | ¬ ∀ (a' b : Layer) (x y : ℤ), IsLayer none a' →
    IsLayer none b → time a' = a-g*r → time b = a-g*r+g*r →
    |(x:ℝ)-z₀| ≤ S.B r^2 → |(y:ℝ)-(z+j*W)| ≤ S.B r^2 →
    Connected (f w) (v 0) a' b x y (C*g*S.B r)}
  have hJ : ∀ j ∈ Finset.range g, (P.prod P).real (J j) ≤ C*Real.exp (-(c*(g:ℝ)^ν)) := fun j hj' => by
    refine hj (a-g*r) r g z₀ (z+j*W) hr hg' ?_
    have h₁ : (j:ℝ)+1 ≤ g := by exact_mod_cast Finset.mem_range.mp hj'
    have h₂ : (0:ℝ) ≤ j*W := by positivity
    have h₃ : ((j:ℝ)+1)*W ≤ g*W := mul_le_mul_of_nonneg_right h₁ hW.le
    obtain ⟨a₁,a₂⟩ := abs_le.mp hz
    change _ ≤ 2*(g:ℝ)*W
    rw [abs_le]
    constructor <;> nlinarith
  let u := S.B r*(m*b₀-(2*(P₀+1)+C)*g)
  let T : ℝ → Set (Ω × Ω) := fun h => {w | ∃ q : History, panel (a-g*r) (((m:Time)*r:Time):ℝ) (f w) q ∧
    q.start = z₀ ∧ u < h*q.displacement-q.cost (v 0)}
  have hT : ∀ h, (P.prod P).real (T h) ≤ P.real {ω | u < excess N M v h (m*r) ω} := fun h =>
    start_tail hα hm v (a-g*r) h u z₀ (m*r)
  have ht : (((m:Time)*r:Time):ℝ) = (g+l)*r := by push_cast; rw [hgl']
  have hsub : (P.prod P).real {w | Over (v 0) (p/S.B r) (lam/S.B r) (m*S.B r) U a (l*r) z b₀ (f w)} ≤
      (P.prod P).real ((⋃ j ∈ Finset.range g, J j) ∪ (T ((p+lam)/S.B r) ∪ T ((p-lam)/S.B r))) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [lineInput.{u}.2.2 α hα Ω P N M hm] with w hw hover
    by_contra hn
    obtain ⟨hn₁,hn₂⟩ := not_or.mp hn
    refine hn₂ ?_
    have hmpos : (0:ℝ) < m := by rw [← hgl']; positivity
    have hreach : ∀ y : ℤ, (y:ℝ) ∈ Ico z (z+g*S.B r^2) → Connected (f w) (v 0)
        (before (a-g*r)) (before a) z₀ y (C*g*S.B r) := fun y hy => by
      let j := ⌊((y:ℝ)-z)/W⌋₊
      have h₀ : 0 ≤ ((y:ℝ)-z)/W := div_nonneg (by linarith [hy.1]) hW.le
      have h₁ : (j:ℝ)*W ≤ y-z := (le_div_iff₀ hW).mp (Nat.floor_le h₀)
      have h₂ : (y:ℝ)-z < (j+1)*W := (div_lt_iff₀ hW).mp (Nat.lt_floor_add_one _)
      have h₃ : j < g := by
        have h₄ : ((y:ℝ)-z)/W < g := by
          rw [div_lt_iff₀ hW]
          linarith [hy.2]
        exact (Nat.floor_lt h₀).mpr h₄
      have h₅ : w ∉ J j := fun h => hn₁ (mem_biUnion (Finset.mem_range.mpr h₃) h)
      refine not_not.mp h₅ _ _ z₀ y (.inl rfl) (.inl rfl) rfl (sub_add_cancel a _).symm ?_ ?_
      · rw [sub_self,abs_zero]
        exact hW.le
      · change _ ≤ W
        rw [abs_le]
        constructor <;> linarith
    obtain ⟨σ,hσ,q,hq,hs,hu⟩ := over_start (lineInput.{u}.2.1 _ hw.1).1 (g := g) (C := C) (z₀ := z₀) hB
      hmpos hg' hp hl₀ hl₁ hz hU hreach hover
    have hq' : panel (a-g*r) (((m:Time)*r:Time):ℝ) (f w) q := by rwa [ht]
    rcases hσ with rfl | rfl
    · exact .inl ⟨q,hq',hs,hu⟩
    · exact .inr ⟨q,hq',hs,by rw [sub_eq_add_neg]; exact hu⟩
  refine hsub.trans ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
  · refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hJ).trans ?_)
    rw [Finset.card_range,nsmul_eq_mul]
  · exact (measureReal_union_le _ _).trans (add_le_add (hT _) (hT _))

end TetrominoDeposition.Shells.Tilted
