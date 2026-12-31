/-
Le Chen. P:sh-chord B2. A slow path of bounded shortfall in a small box. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Joining.Tally
public import TetrominoDeposition.Sh.ChordEdge.Joining.Grid
public import TetrominoDeposition.Sh.ChordEdge.Joining.Offers

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Joining

open Graphical Cell

open Link.MarkReplace Boxes
open Edge (row rev maxSum listOf signedBall)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {r T v M D C L c p σ ρ b ε η d δ A H u a : ℝ} {k : ℕ} {t : Time}

lemma travel_grid (hρ : 0 < ρ) (hr : 0 < r) {x : ℕ → ℤ}
    (h : travel r k x ≤ D * k) : travel (ρ*r) k x ≤ D/ρ * k := by
  rw [div_mul_eq_mul_div,le_div_iff₀ hρ,travel,Finset.sum_mul]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) h
  unfold disp
  rw [abs_div,abs_div,abs_mul,abs_of_pos hρ,abs_of_pos hr]
  field_simp

lemma slow_box (h : Inputs μ P N B)
    (ht : TiltTest μ P N B (chordSpeed μ P N B))
    (hs : IsChordSlope (chordSpeed μ P N B) p) (hp : p ≤ 1-δ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hA : 0 < A) (he : A * δ = 8 * (C+1))
    (hr : 1 ≤ r) (hw : 1 ≤ ρ*r) (hρ : 0 < ρ) (hT : r ≤ T)
    (he' : ∀ k : ℕ, 1 ≤ k →
      let v := chordSpeed μ P N B 0
      let M := scale μ P N B v T r
      AtLeast P (7/8) fun ω => ∀ x q, Chain (N ω) (B ω) (chordTime μ r) k x q →
        travel r k x ≤ D*k ∧
        (∑ j ∈ Finset.range k, max (gain v M r q j) 0) ≤ C*k ∧
        (∑ j ∈ Finset.range k, max (|disp r x j| - 1) 0) ≤ δ/8*k) :
    let v := chordSpeed μ P N B 0
    let M := scale μ P N B v T r
    AtLeast P (rare (budget (D/ρ)) (δ/8)) fun ω =>
      ∃ y ∈ Icc 0 (⌊ρ*r⌋₊:ℤ), ∃ x q : ℤ,
        passage (N ω) (B ω) 0 (chordTime μ r) x y = ↑q ∧
        0 < ticket v M r δ A (x-y) q := by
  obtain ⟨Q,hQ,hc,g,hg,hm⟩ := build_model h
  obtain ⟨k,hk,hk'⟩ := ((ht p hs r T (-A) hr hT 1 (1/8) one_pos
    (by norm_num)).and (eventually_ge_atTop 1)).exists
  have hM : 0 < scale μ P N B (chordSpeed μ P N B 0) T r :=
    zero_lt_one.trans_le (scale_one hr)
  refine grid hc hg hm hw (ticket_mono _ _ _ _ hM) (by positivity) (by linarith) hk' ?_
  refine (hk.both (he' k hk') (c:=3/4) (by norm_num)).weaken le_rfl ?_
  rintro ω ⟨⟨x,q,hx,hq⟩,hb⟩
  obtain ⟨hd,hb,hu⟩ := hb x q hx
  exact ⟨x,q,hx,travel_grid hρ (zero_lt_one.trans_le hr) hd,tally hp hδ hA he hq hb hu⟩

theorem slow (h : Inputs μ P N B) (hl : ListBounds μ P N B (chordSpeed μ P N B 0) D C)
    (ht : TiltTest μ P N B (chordSpeed μ P N B))
    (hs : IsChordSlope (chordSpeed μ P N B) p) (hp : p < 1) (hC : 0 < C) :
    ∃ δ H η : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < H ∧ 0 < η ∧ η ≤ 1 ∧
      ∀ᶠ r : ℝ in atTop, ∀ T : ℝ, r ≤ T →
        let v := chordSpeed μ P N B 0
        let M := scale μ P N B v T r
        AtLeast P η fun ω =>
          Offer (N ω) (B ω) (chordTime μ r) v M r (-1) (-1+δ/4) H := by
  let δ := min 1 (1-p)
  have hδ : 0 < δ := lt_min one_pos (by linarith)
  have hδ' : δ ≤ 1 := min_le_left _ _
  have hp' : p ≤ 1-δ := by linarith [show δ ≤ 1-p from min_le_right _ _]
  let A := 8 * (C+1) / δ
  let ρ := δ/16
  have hA : 0 < A := by unfold A; positivity
  have he : A * δ = 8 * (C+1) := div_mul_cancel₀ _ hδ.ne'
  have hρ : 0 < ρ := by unfold ρ; positivity
  let η := rare (budget (D/ρ)) (δ/8)
  have hη : 0 < η := rare_pos _ (by positivity)
  refine ⟨δ,2*A,min η 1,hδ,hδ',by positivity,lt_min hη one_pos,min_le_right _ _,?_⟩
  filter_upwards [hl (δ/8) (by positivity),eventually_ge_atTop 1,
    eventually_ge_atTop (1/ρ)] with r hf hr hr'
  intro T hT
  have hw : 1 ≤ ρ*r := by rw [mul_comm]; exact (div_le_iff₀ hρ).mp hr'
  have hr0 := zero_lt_one.trans_le hr
  let v := chordSpeed μ P N B 0
  let M := scale μ P N B v T r
  have hM : 0 < M := zero_lt_one.trans_le (scale_one hr)
  have hsmall : ρ*r ≤ r := mul_le_of_le_one_left hr0.le (by unfold ρ; linarith)
  have hs' := slow_box h ht hs hp' hδ hδ' hA he hr hw hρ hT (hf T hT)
  refine hs'.weaken (min_le_left _ _) ?_
  rintro ω ⟨y,⟨hy,hy'⟩,x,q,hq,hf⟩
  have hfl : (⌊ρ*r⌋₊:ℤ) ≤ ⌊r⌋₊ := by exact_mod_cast Nat.floor_mono hsmall
  have hyR : (y:ℝ) ≤ ρ*r := (show (y:ℝ) ≤ ⌊ρ*r⌋₊ by exact_mod_cast hy').trans
    (Nat.floor_le (by positivity))
  refine ⟨x,y,q,Finset.mem_Icc.mpr (by omega),by simpa using hy,?_,hq,?_⟩
  · unfold ticket at hf
    split at hf
    next hx =>
      have hu := (div_le_iff₀ hr0).mp hx.1
      rw [Int.cast_sub] at hu
      unfold ρ at hyR
      nlinarith
    next => norm_num at hf
  · unfold ticket at hf
    split at hf
    next hx =>
      have hu := (le_div_iff₀ hM).mp hx.2
      dsimp only [v,M] at hu
      linarith
    next => norm_num at hf

end TetrominoDeposition.Sh.ChordEdge.Joining
