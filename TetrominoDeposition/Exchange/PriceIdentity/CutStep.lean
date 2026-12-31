/-
Le Chen. Adjacency of the two rightmost positions and an E launch at the
first separation clock time, from selPos step rules and pure arithmetic.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.Coalescence
public import TetrominoDeposition.Exchange.PriceIdentity.TransitionArith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell

lemma bool_eq_true_of_false_imp {bv : Bool} (h : bv = false → False) : bv = true := by
  cases bv with
  | false => exact (h rfl).elim
  | true => rfl

/-- Uniform form of the selPos step below `u`. -/
lemma selPos_step_uniform {n : Counts} {b : Bits} (hn : good n) {hor u : Time}
    (hu0 : (0 : Time) < u) (hu : u ≤ hor) (y : ℤ) :
    ∃ s₀ : Time, s₀ < u ∧ ∃ d : ℤ,
      (d = 0 ∨ d = 1 ∨ d = -1) ∧
      (b (selPos n b hor u y, leftLim (n (selPos n b hor u y)) u) = false → d = 0) ∧
      (∀ s ∈ Ioo s₀ u, selPos n b hor s y = selPos n b hor u y + d) ∧
      (d ≠ 0 → ring n (selPos n b hor u y) u) := by
  by_cases hr : ring n (selPos n b hor u y) u
  · obtain ⟨s₀, hs0u, hstep⟩ := selPos_step_ring hn hu0 hu hr
    refine ⟨s₀, hs0u, rParents n b hor
      (selPos n b hor u y, leftLim (n (selPos n b hor u y)) u),
      rParents_three n b hor _ _, ?_, hstep, fun _ => hr⟩
    exact fun h => rParents_zero_of_not_E n b hor _ _ h
  · obtain ⟨s₀, hs0u, hstep⟩ := selPos_step_noRing hn hu0 hu hr
    refine ⟨s₀, hs0u, 0, Or.inl rfl, fun _ => rfl, ?_, fun h => absurd rfl h⟩
    intro s hs
    rw [add_zero]
    exact hstep s hs

/-- At the first separation clock cut `u`, posJ is one above posA and an E launch
occurs at site posA(u) or site posA(u) + 1. -/
lemma cut_adjacent_and_Elaunch {n : Counts} {b : Bits} (hn : good n) {hor u : Time}
    (hu0 : (0 : Time) < u) (huhor : u ≤ hor) (l : Ordered.Offers)
    (hlj : ∀ k : Fin l.size, l.site k < l.j)
    (hErat : ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < (u : ℝ) →
      PriceSample.posA n b hor l (Real.toNNReal (q : ℝ)) =
        PriceSample.posJ n b hor l (Real.toNNReal (q : ℝ)))
    (hNotEq : PriceSample.posA n b hor l u ≠ PriceSample.posJ n b hor l u) :
    PriceSample.posJ n b hor l u = PriceSample.posA n b hor l u + 1 ∧
      ((ring n (PriceSample.posA n b hor l u) u ∧
          b (PriceSample.posA n b hor l u, leftLim (n (PriceSample.posA n b hor l u)) u) = true) ∨
        (ring n (PriceSample.posA n b hor l u + 1) u ∧
          b (PriceSample.posA n b hor l u + 1,
            leftLim (n (PriceSample.posA n b hor l u + 1)) u) = true)) := by
  choose s₀ hs0 d hthree hmark hbelow hring using
    (fun y : ℤ => selPos_step_uniform (b := b) hn hu0 huhor y)
  set Yset : Finset ℤ := (maxIdx n b hor l).image (fun k => l.site k) ∪ {l.j} with hYset
  have hjY : l.j ∈ Yset := Finset.mem_union.mpr (Or.inr (Finset.mem_singleton_self _))
  have hYne : Yset.Nonempty := ⟨l.j, hjY⟩
  have hTne : (Yset.image s₀).Nonempty := hYne.image s₀
  set s_low := (Yset.image s₀).max' hTne with hs_low
  have hslow_u : s_low < u := by
    rw [hs_low, Finset.max'_lt_iff]
    intro t ht
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp ht
    exact hs0 y
  have hs_low_s0 (y : ℤ) (hy : y ∈ Yset) : s₀ y ≤ s_low := by
    rw [hs_low]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem s₀ hy)
  have hL_lt : max (s_low : ℝ) 0 < (u : ℝ) := by
    apply max_lt
    · exact_mod_cast hslow_u
    · exact hu0
  obtain ⟨q, hLq, hqu⟩ := exists_rat_btwn hL_lt
  have hq0 : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hLq
  have hq0' : (0 : ℚ) < q := by exact_mod_cast hq0
  have hqs_real : ((Real.toNNReal (q : ℝ) : Time) : ℝ) = (q : ℝ) :=
    Real.coe_toNNReal (q : ℝ) hq0.le
  have hqs_pos : (0 : ℝ) < ((Real.toNNReal (q : ℝ) : Time) : ℝ) := by
    rw [hqs_real]; exact hq0
  have hqs_u : ((Real.toNNReal (q : ℝ) : Time) : ℝ) < (u : ℝ) := by
    rw [hqs_real]; exact hqu
  set qs : Time := Real.toNNReal (q : ℝ) with hqs
  have hqs_lt_u : qs < u := by exact_mod_cast hqs_u
  have hqs_le_hor : qs ≤ hor := (le_of_lt hqs_lt_u).trans huhor
  have hqs_mem (y : ℤ) (hy : y ∈ Yset) : qs ∈ Ioo (s₀ y) u := by
    constructor
    · have h2 : (s₀ y : ℝ) ≤ (s_low : ℝ) := by exact_mod_cast hs_low_s0 y hy
      have h3 : (s_low : ℝ) < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hLq
      have h4 : (s₀ y : ℝ) < ((qs : Time) : ℝ) := by
        rw [hqs, Real.coe_toNNReal (q : ℝ) hq0.le]
        linarith
      exact_mod_cast h4
    · exact hqs_lt_u
  have hE_qs : PriceSample.posA n b hor l qs = PriceSample.posJ n b hor l qs := by
    rw [hqs]
    exact hErat q hq0 hqu
  set z := PriceSample.posA n b hor l u with hz
  set m' := PriceSample.posJ n b hor l u with hm'
  set m := PriceSample.posJ n b hor l qs with hm
  have hz_le_m' : z < m' := by
    apply lt_of_le_of_ne (posA_le_posJ hn huhor l hlj)
    exact hNotEq
  have hJ_u : selPos n b hor u l.j = m' := (posJ_eq_selPos_j hn huhor l).symm
  have hJ_qs : selPos n b hor qs l.j = m := (posJ_eq_selPos_j hn hqs_le_hor l).symm
  have hJ_mem := hqs_mem l.j hjY
  have hjm : m = m' + d l.j := by
    have h := hbelow l.j qs hJ_mem
    rw [hJ_u, hJ_qs] at h
    exact h
  obtain ⟨k_a, hk_a, hka_eq⟩ := exists_maxIdx_selPos_eq_posA hn huhor l
  have hya_mem : l.site k_a ∈ Yset :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ hk_a))
  have hya_step := hbelow (l.site k_a) qs (hqs_mem _ hya_mem)
  rw [hka_eq] at hya_step
  have hza_eq : selPos n b hor u (l.site k_a) = z := hka_eq
  have hba_def : selPos n b hor qs (l.site k_a) = z + d (l.site k_a) := hya_step
  have hba_le : selPos n b hor qs (l.site k_a) ≤ m := by
    have hle := selPos_site_le_posA hn hqs_le_hor l hk_a
    rw [hE_qs] at hle
    exact hle
  obtain ⟨k_b, hk_b, hkb_eq⟩ := exists_maxIdx_selPos_eq_posA hn hqs_le_hor l
  have hyb_mem : l.site k_b ∈ Yset :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ hk_b))
  set c := selPos n b hor u (l.site k_b) with hc
  have hc_le : c ≤ z := selPos_site_le_posA hn huhor l hk_b
  have hkb_m : selPos n b hor qs (l.site k_b) = m := hkb_eq.trans hE_qs
  have hcb : m = c + d (l.site k_b) := by
    have h := hbelow (l.site k_b) qs (hqs_mem _ hyb_mem)
    rw [hkb_m] at h
    exact h
  -- Mark / ring hypotheses for transition_arith with P x = E ring at x, u
  let P : ℤ → Prop := fun x => ring n x u ∧ b (x, leftLim (n x) u) = true
  have hPa : d (l.site k_a) ≠ 0 → P z := by
    intro hd
    have hrz : ring n z u := by
      have h := hring (l.site k_a) hd
      rw [hza_eq] at h
      exact h
    have hmz : b (z, leftLim (n z) u) = false → d (l.site k_a) = 0 := by
      have h := hmark (l.site k_a)
      rw [hza_eq] at h
      exact h
    exact ⟨hrz, bool_eq_true_of_false_imp (fun hb => hd (hmz hb))⟩
  have hPb : d (l.site k_b) ≠ 0 → P c := by
    intro hd
    have hrc : ring n c u := hring (l.site k_b) hd
    have hmc := hmark (l.site k_b)
    rw [← hc] at hmc
    exact ⟨hrc, bool_eq_true_of_false_imp (fun hb => hd (hmc hb))⟩
  have hPJ : d l.j ≠ 0 → P m' := by
    intro hd
    have hrj : ring n m' u := by
      have h := hring l.j hd
      rw [hJ_u] at h
      exact h
    have hmj : b (m', leftLim (n m') u) = false → d l.j = 0 := by
      have h := hmark l.j
      rw [hJ_u] at h
      exact h
    exact ⟨hrj, bool_eq_true_of_false_imp (fun hb => hd (hmj hb))⟩
  have hPuniq : ∀ x y, P x → P y → x = y := by
    intro x y hx hy
    exact ring_unique_site hn.1 hx.1 hy.1
  obtain ⟨hadj, hPor⟩ := transition_arith P z m' m c _ (d (l.site k_a)) (d (l.site k_b)) (d l.j)
    hz_le_m' hba_def hba_le hcb hc_le hjm
    (hthree (l.site k_a)) (hthree (l.site k_b)) (hthree l.j)
    hPa hPb hPJ hPuniq
  refine ⟨?_, ?_⟩
  · exact hadj
  · exact hPor

end TetrominoDeposition.Exchange.PriceIdentity
