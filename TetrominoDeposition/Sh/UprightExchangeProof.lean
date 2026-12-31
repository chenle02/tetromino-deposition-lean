/-
Le Chen. T:sh-order, I14f. J3 of L:sh-i14. E:sh-bar-exchange-I14 for the full integrals.
Restore the two rows of the determinant after the saving on the bulk. Book, Chapter 20. The
algebra follows Sh/Swap/MassProofAlgebra of SQ2.
-/
module

public import TetrominoDeposition.Sh.UprightExchangeProofCopies
public import TetrominoDeposition.Sh.UprightExchangeProofSelect
public import TetrominoDeposition.Sh.UprightExchangeProofRates
public import TetrominoDeposition.Ordered.Parameters
public import TetrominoDeposition.Ordered.Products

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Matching.Supply

open Shells.Variables (Scales)
open Upright.Cuts (MassBound eta)
open Upright.Refill (CapBound Positive)

universe u

/-- The parameters of the book lie in the range. -/
lemma special_range {S : Scales} {g : ℝ → ℝ} (hs : S.Physical g) {c : ℝ} (hc : 0 < c) :
    let ρ := min (1/4) (c/3)
    Range S c ρ ρ (eta S * ρ / 16) := by
  obtain ⟨_,hr,_,hr',ha,he,_⟩ :=
    Ordered.weight_parameters S.a S.b c hs.a_pos (by linarith [hs.b_lt]) hc
  exact ⟨⟨hr,hr'⟩,⟨hr,le_rfl⟩,ha,he.le⟩

/-- Change one product. The rows reversed control the other sign. -/
lemma change_product {x y u v S R : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : u ≤ x) (hy : v ≤ y)
    (hl : x ≤ S) (hr : y ≤ S) (ha : x-u ≤ R) (hb : y-v ≤ R) :
    x*y - u*v ∈ Icc 0 (2*R*S) := by
  have h₁ := mul_le_mul ha hr (hv.trans hy) ((sub_nonneg.mpr hx).trans ha)
  have h₂ := mul_le_mul hb (hx.trans hl) hu ((sub_nonneg.mpr hy).trans hb)
  exact ⟨sub_nonneg.mpr (mul_le_mul hx hy hv (hu.trans hx)),by linarith⟩

lemma determinant {z w : Ordered.Totals} {S R B : ℝ}
    (hz : Swap.Supply.Row z S R) (hw : Swap.Supply.Row w S R)
    (h : |z.bulkX*w.bulkY - z.bulkY*w.bulkX| ≤ B) :
    |z.x*w.y - z.y*w.x| ≤ B + 2*R*S := by
  obtain ⟨zx,zy,za,zb,zc,zd⟩ := hz
  obtain ⟨wx,wy,wa,wb,wc,wd⟩ := hw
  obtain ⟨p,q⟩ := change_product (S := S) (R := R) zx wy za wb
    (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨r,s⟩ := change_product (S := S) (R := R) zy wx zb wa
    (by linarith) (by linarith) (by linarith) (by linarith)
  rw [abs_le] at h ⊢
  constructor <;> linarith

lemma bulk_sum {z : Ordered.Totals} {S R : ℝ} (h : Swap.Supply.Row z S R) :
    z.bulkX + z.bulkY ∈ Icc 0 S :=
  ⟨add_nonneg h.1 h.2.1,(add_le_add h.2.2.1 h.2.2.2.1).trans h.2.2.2.2.1⟩

/-- J3 on the whole range, at the parameters of J1 and J2. -/
theorem estimate (U : PriceUnits) {S : Scales} {g : ℝ → ℝ} (hs : S.Physical g) {P₅ : ℝ}
    (hB : MassBound.{u} S 4 (1/4) P₅) {c₁ b₀ ρ ζ a : ℝ} (hC : CapBound.{u} S b₀)
    (hr : Range S c₁ ρ ζ a) (hP : Positive.{u} S ρ ζ b₀) (hE : Exchanges S b₀ ρ ζ a) :
    FlatSubtraction.Determinant.{u} S ζ a := by
  obtain ⟨M,B,rfl,rfl,rfl,rfl,rfl,hM,hG,hf,hcr⟩ := hE
  obtain ⟨δ,hδ,hrow⟩ := rows U hs hB hC hP hr
  obtain ⟨γ,hγ,hle,hsel⟩ := selection hM hG ⟨hr.1.1,(lt_min_iff.mp hr.1.2).1⟩ hf hcr hδ
  refine ⟨γ,18,hγ,by norm_num,?_⟩
  filter_upwards [hrow γ hγ,hsel,eventually_ge_atTop 1] with n hrow hsel hn
  intro Ω _ P _ N hN l h hl hh
  let lists := fun k : Bool => if k then h else l
  let t : Swap.Trial := ⟨B,M,n,lists⟩
  have hallow : t.Allowed := by
    intro k
    cases k
    · exact hl
    · exact hh
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hT : 0 < t.T := Real.rpow_pos_of_pos (by linarith) _
  have hL : 0 < t.L := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  obtain ⟨f₁,r₁⟩ := hrow Ω P N hN l hl
  obtain ⟨f₂,r₂⟩ := hrow Ω P N hN h hh
  obtain ⟨hreg,em,es⟩ := two_copies (t := t) U hM hT hL hN (by
    intro k
    cases k
    · exact f₁
    · exact f₂)
  have hp : (0:ℝ) ≤ (n:ℝ)^γ := by positivity
  have key := hsel lists hallow hreg (by
    refine em.trans_le ?_
    rw [sq]
    exact mul_le_mul (bulk_sum r₁).2 (bulk_sum r₂).2 (bulk_sum r₂).1 hp)
  have key' := es ▸ key
  refine (determinant r₁ r₂ key').trans ?_
  linarith [Ordered.loss_product hn' hγ hle hp le_rfl (le_refl ((n:ℝ)^(-δ)))]

end TetrominoDeposition.Sh.Upright.Matching.Supply

namespace TetrominoDeposition.Sh

/-- I14f at the statement. -/
theorem uprightExchange.{u} : UprightExchange.{u} := by
  intro U S g hs P₅ hB c₁ hc _ b₀ _ _ hC h
  have main := fun ρ ζ a hr => Upright.Matching.Supply.estimate U hs hB hC hr
    (h ρ ζ a hr).1 (h ρ ζ a hr).2
  have hr := Upright.Matching.Supply.special_range hs hc
  exact ⟨main,hr,main _ _ _ hr⟩

end TetrominoDeposition.Sh
