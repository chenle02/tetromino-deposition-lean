/-
Le Chen. T:sh-order. One local test list admitting a suitable slab. Book, Chapter 20.
Constants precede the list length, slab duration, space, time and observed site.
-/
module

public import TetrominoDeposition.Sh.Contacts.GreedyBoxes
public import TetrominoDeposition.Cell.SlabRegionNumbers

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical
open Cell (ClockField Bits fieldOf)
open Cell.BoxRedraw (strip)
open Cell.SpatialTest (IsLocal box)
open Cell.Redraw (TestList failed)
open AnchorTest (band)

/-- Beyond the list scale pay for every possible slab, absorbing their
number with half the exponent. -/
private lemma greedy_cost {om : ℝ} (h1 : om < 1) (L : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ 2 * ((L : ℝ)+1) ≤ K ∧
      ∀ X Y : ℝ, 1 ≤ Y → X ≤ Y →
        X * Real.exp (-(Y^(1-om))) ≤ K * Real.exp (-(1/2 * Y^(1-om))) := by
  obtain ⟨D,hD,hpoly⟩ := Cell.Slab.poly_exp (K := 1) (d := 1/2) (β := 1-om)
    zero_le_one (by norm_num) (by linarith)
  let K := max D (2 * ((L : ℝ)+1))
  have hDK : D ≤ K := le_max_left _ _
  refine ⟨K,hD.trans hDK,le_max_right _ _,fun X Y hY hX => ?_⟩
  have hB := hpoly Y hY
  rw [Real.rpow_one] at hB
  have h : X ≤ D * Real.exp (1/2 * Y^(1-om)) :=
    (hX.trans (le_add_of_nonneg_left zero_le_one)).trans hB
  calc
    _ ≤ D * Real.exp (1/2 * Y^(1-om)) * Real.exp (-(Y^(1-om))) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = D * Real.exp (-(1/2 * Y^(1-om))) := by
      rw [mul_assoc,← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hDK (Real.exp_pos _).le

/-- The short scales share a single entry. The long scales are paid for
separately, so that the surviving slab works at every scale. -/
theorem greedy_list.{u} {L : ℕ} {om : ℝ}
    (hL : 1 ≤ L) (h0 : 0 < om) (h1 : om < 1) :
    ∃ K c : ℝ, 1 ≤ K ∧ 0 < c ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
        {m : ℕ} {h : ℝ} {s₀ s ℓ : Time} {i : ℤ} {E : ℕ → ℕ → Set ClockField},
      MarkedClocks α P N M → 1 ≤ m → 1 ≤ h → h ≤ (ℓ : ℝ) → s₀ ≤ s →
      (∀ q < m, ∀ j : ℕ, IsLocal
        (strip (band i ((L : ℝ) * max (h + m * (ℓ : ℝ)) ((2 : ℝ)^j * ℓ)))
          (blockEnd s₀ ℓ (q + L * 2^j)) (blockEnd s₀ ℓ q)) (E q j)) →
      (∀ q < m, ∀ j : ℕ, 2^j ≤ m →
        P {ω | fieldOf (N ω) (M ω) ∈ E q j} ≤ ENNReal.ofReal
          (Real.exp (-((m * (ℓ : ℝ))^(1-om)) * (((L * 2^j : ℕ) : ℝ) / m)) / ((m : ℝ)+1))) →
      (∀ q < m, ∀ j : ℕ, m ≤ 2^j →
        P {ω | fieldOf (N ω) (M ω) ∈ E q j} ≤
          ENNReal.ofReal (Real.exp (-(((2 : ℝ)^j * ℓ)^(1-om))))) →
      ∃ (lev : ℕ → ℕ) (u : ℕ → Time) (z : ℕ → ℤ) (F : ℕ → Set ClockField),
        TestList P N M s i om 1 K c h lev u z (fun _ => univ) F ∧
        ∀ H, H ∉ failed s (fun _ => univ) F → ∃ q < m, ∀ j, H ∉ E q j := by
  obtain ⟨K,hK,hsize,cost⟩ := greedy_cost h1 L
  refine ⟨K+1,(1/2)/2,by linarith,by norm_num,?_⟩
  intro Ω _ P _ N M α m h s₀ s ℓ i E hc hm hh hℓ hs hE small large
  have hl : 1 ≤ (ℓ : ℝ) := hh.trans hℓ
  have hy (e : ℕ) : 1 ≤ greedyRadius m ℓ e := hl.trans (greedyRadius_lower hm hl e).1
  have hP (e : ℕ) : P {ω | fieldOf (N ω) (M ω) ∈ greedyEvent E m e} ≤
      ENNReal.ofReal (K * Real.exp (-(1/2 * (greedyRadius m ℓ e)^(1-om)))) := by
    have he := hy e
    cases e with
    | zero =>
      rw [greedyRadius] at he
      rw [greedyEvent,greedyRadius]
      have hJ : 2^(Nat.log 2 m) ≤ m := Nat.pow_log_le_self 2 (by omega)
      have ha : 0 ≤ (m * (ℓ : ℝ))^(1-om) := by positivity
      have c := cost 1 _ he he
      rw [one_mul] at c
      refine le_trans ?_ (ENNReal.ofReal_le_ofReal c)
      refine allBad_prob hc hL hJ ha (greedy_small_local hm hE) ?_
      intro q hq j hj
      have hj' := (Nat.pow_le_pow_right (by decide : 0 < 2) hj).trans hJ
      refine (small q hq j hj').trans (ENNReal.ofReal_le_ofReal ?_)
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
        (add_le_add_left (Nat.cast_le.mpr (Nat.log_le_self 2 m)) _)
    | succ j =>
      rw [greedyRadius] at he
      rw [greedyEvent,greedyRadius]
      split
      · next hbig =>
        let U := fun q : Fin m => {ω | fieldOf (N ω) (M ω) ∈ E q.val j}
        have eu : {ω | fieldOf (N ω) (M ω) ∈ ⋃ q : Fin m, E q.val j} = ⋃ q, U q := by
          ext ω
          simp only [U,mem_ofPred_eq,mem_iUnion]
        have hmY : (m : ℝ) ≤ (2 : ℝ)^j * ℓ :=
          le_trans (by exact_mod_cast hbig.le : (m : ℝ) ≤ (2 : ℝ)^j)
            (le_mul_of_one_le_right (by positivity) hl)
        rw [eu]
        refine (measure_iUnion_fintype_le P U).trans ?_
        refine (Finset.sum_le_sum (fun (q : Fin m) _ => large q.val q.isLt j hbig.le)).trans ?_
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
          ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
        exact ENNReal.ofReal_le_ofReal (cost _ _ he hmY)
      · simp
  obtain ⟨lev,u,z,F,hlist,pass⟩ := Cell.Slab.list_of_tests
    (c₀ := 1) (h := h) (μ := P) (N := N) (M := M) (s := s) (c := 1/2)
    h0 h1 hK (by norm_num) i (greedyRadius m ℓ) (fun _ => s₀) (fun _ => i) (greedyEvent E m)
    hy (fun e => by rw [one_mul]; exact hℓ.trans (greedyRadius_lower hm hl e).1)
    (fun _ => hs) (greedy_local hm hℓ hsize hE) hP (greedy_count hm hl hK)
  exact ⟨lev,u,z,F,hlist,fun H hH => greedy_good (pass H hH)⟩

end TetrominoDeposition.Sh.Contacts
