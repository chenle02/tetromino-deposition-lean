/-
Le Chen. L:mix-n-g02: a change of colour near a tie, followed
by a wait that passes its tests, with launches of the extra row that pay, gains one sticky
unit. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.NearTieBox
public import TetrominoDeposition.Mix.NearTieWindow
public import TetrominoDeposition.Cell.IncrementPricesEarly

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace TetrominoDeposition.Mix

open Graphical
open Cell Cell.IncrementPrices Cell.Competition

namespace NearTie

open scoped Classical

variable {x : ClockField} {t s Δ u : Time} {Λ Λ' : Finset ℤ} {U V₁ V₂ : List SKey}
  {w₀ w : SKey} {c k m : ℤ} {j : ℕ} {α : unitInterval}

/-! ### Counts near a time -/

/-- A count that does not move just after any time. -/
def steady (f : Time → ℕ) : Prop := ∀ v : Time, ∀ᶠ w in 𝓝[>] v, f w = f v

lemma readCount_steady {f : Time → ℕ} (hm : Monotone f) (hs : steady f) (v : Time) :
    readCount (v,f) = f v := by
  obtain ⟨k,hk⟩ := ((after_tendsto v).eventually (hs v)).exists
  refine le_antisymm ?_ (le_ciInf fun k => hm (lt_after k v).le)
  exact (ciInf_le (OrderBot.bddBelow _) k).trans hk.le

lemma field_steady {n : Counts} (hn : regular n) (B : Bits) (p : Tag) :
    steady (fieldOf n B p) := fun v =>
  ((((decomposition n hn B).2 p.2).1 p.1).2.2.1.isRightContinuous v).eventually
    (IsOpen.mem_nhds (isOpen_discrete {fieldOf n B p v}) rfl)

lemma field_readable {n : Counts} (hn : regular n) (B : Bits) (t : Time) :
    readable (fieldOf n B) t :=
  ⟨fun p => (((decomposition n hn B).2 p.2).1 p.1).2.1,fun w hw _ =>
    point_le_iff (x := fieldOf n B) (p := w.1) ((decomposition n hn B).2 w.1.2).1 hw⟩

lemma removed_steady (h : ∀ p, steady (x p)) (p₀ : Tag) (u : Time) (p : Tag) :
    steady (removeAt p₀ u x p) := by
  intro v
  have h1 : ∀ᶠ v' in 𝓝[>] v, (u ≤ v' ↔ u ≤ v) := by
    by_cases hu : u ≤ v
    · filter_upwards [self_mem_nhdsWithin] with v' hv
      exact iff_of_true (hu.trans (le_of_lt hv)) hu
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (not_le.mp hu))] with v' hv
      exact iff_of_false (not_le.mpr hv) hu
  filter_upwards [h p v, h1] with v' e1 e2
  simp only [removeAt, e1, e2]

lemma removed_mono (hx : readable x t) (h0 : w₀.2 < x w₀.1 t) (p : Tag) :
    Monotone (removeAt w₀.1 (tstamp x t w₀) x p) := by
  intro a b hab
  have h1 := hx.1 p hab
  simp only [removeAt]
  by_cases hp : w₀.1 = p
  · subst hp
    by_cases ha : tstamp x t w₀ ≤ a
    · simp only [ha, ha.trans hab, and_self, ite_true]; omega
    · by_cases hb : tstamp x t w₀ ≤ b
      · have h2 := (hx.2 w₀ h0 b).1 hb
        have h3 : ¬ w₀.2 < x w₀.1 a := fun h => ha ((hx.2 w₀ h0 a).2 h)
        simp only [ha, hb, and_false, and_true, ite_true, ite_false]; omega
      · simpa only [ha, hb, and_false, ite_false] using h1
  · simpa only [hp, false_and, ite_false] using h1

/-! ### What a passed test says -/

/-- For small fractions, the S count of a site near the change stays close to its mean. -/
lemma noise_ok {f : Time → ℕ} (hs : steady f) (hα : 0 < (α : ℝ)) (h1 : s - Δ/2 < u) (h2 : u < s)
    (h : ∀ ρ : ℚ, 0 ≤ ρ → ρ ≤ 1 → |√(α:ℝ) * ((f s : ℝ) - f (s-(ρ:ℝ).toNNReal*(Δ/2))) -
      √(α:ℝ) * (1-α) * ((ρ:ℝ) * (Δ/2))| ≤ 4) :
    (f s : ℝ) - f u ≤ (1-α) * ((s:ℝ) - u) + 4/√(α:ℝ) := by
  have hq : 0 < √(α:ℝ) := Real.sqrt_pos.mpr hα
  obtain ⟨e,he,hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' h2).1 (hs u)
  have hD : (s:ℝ) - u < Δ/2 := by
    have h3 : s < u + Δ/2 := not_le.mp fun h3 => h1.not_ge (le_tsub_of_add_le_right h3)
    have := NNReal.coe_lt_coe.mpr h3
    push_cast at this; linarith
  have h2' : (u:ℝ) < s := NNReal.coe_lt_coe.mpr h2
  have he' : (u:ℝ) < e := NNReal.coe_lt_coe.mpr he
  have hD0 : 0 < (Δ:ℝ)/2 := by linarith
  have u0 : (0:ℝ) ≤ u := u.2
  have hm : (u:ℝ) < min (e:ℝ) s := lt_min he' h2'
  obtain ⟨ρ,r1,r2⟩ := exists_rat_btwn (show ((s:ℝ) - min (e:ℝ) s)/(Δ/2) < ((s:ℝ)-u)/(Δ/2) from
    div_lt_div_of_pos_right (by linarith) hD0)
  have r3 : (0:ℝ) ≤ ρ :=
    (div_nonneg (sub_nonneg.mpr (min_le_right _ _)) hD0.le).trans r1.le
  rw [div_lt_iff₀ hD0] at r1
  rw [lt_div_iff₀ hD0] at r2
  have r4 : (ρ:ℝ) ≤ 1 := by
    by_contra hh
    nlinarith [not_le.mp hh]
  have hv : ((s-(ρ:ℝ).toNNReal*(Δ/2) : Time) : ℝ) = s - ρ*(Δ/2) := by
    have h4 : (((ρ:ℝ).toNNReal*(Δ/2) : Time) : ℝ) = ρ*(Δ/2) := by
      rw [NNReal.coe_mul, Real.coe_toNNReal _ r3]; push_cast; rfl
    rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by rw [h4]; linarith)), h4]
  have hin : s-(ρ:ℝ).toNNReal*(Δ/2) ∈ Ioo u e := by
    constructor
    · refine NNReal.coe_lt_coe.mp ?_
      rw [hv]; linarith
    · refine NNReal.coe_lt_coe.mp ?_
      rw [hv]; linarith [min_le_left (e:ℝ) s]
  have h5 := h ρ (by exact_mod_cast r3) (by exact_mod_cast r4)
  rw [show f (s-(ρ:ℝ).toNNReal*(Δ/2)) = f u from hsub hin] at h5
  have h6 := (abs_le.mp h5).2
  have h7 : √(α:ℝ) * ((1-α) * ((ρ:ℝ)*(Δ/2))) ≤ √(α:ℝ) * ((1-α) * ((s:ℝ)-u)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r2.le (by linarith [α.2.2])) hq.le
  have h8 : √(α:ℝ) * (4/√(α:ℝ)) = 4 := by field_simp
  refine le_of_mul_le_mul_left ?_ hq
  rw [mul_add, h8]
  linarith

/-- At the time of the launch j its stream has at most j+1 launches. -/
lemma count_le (hx : readable x t) {p : Tag} (hp : p.1 ∈ Λ') {A D : List SKey}
    (hl : listed x Λ' t (A ++ (p,j) :: D)) : x p (tstamp x t (p,j)) ≤ j + 1 := by
  have h1 := List.pairwise_append.1 hl.2
  have h2 := List.pairwise_cons.1 h1.2.1
  by_contra hh
  have a0 : j + 1 < x p t := (not_le.mp hh).trans_le (hx.1 p (arrival_horizon _ _ _ _))
  have a2 : tstamp x t (p,j+1) ≤ tstamp x t (p,j) := (hx.2 (p,j+1) a0 _).2 (not_le.mp hh)
  have a5 : j + 1 < x p (tstamp x t (p,j+1)) := (hx.2 (p,j+1) a0 _).1 le_rfl
  have a3 : tstamp x t (p,j) ≤ tstamp x t (p,j+1) :=
    (hx.2 (p,j) ((Nat.lt_succ_self j).trans a0) _).2 ((Nat.lt_succ_self j).trans a5)
  rcases List.mem_append.1 ((hl.1 (p,j+1)).2 ⟨hp,a0⟩) with g|g
  · exact absurd a2 (not_le.mpr (h1.2.2 _ g _ List.mem_cons_self))
  rcases List.mem_cons.1 g with g|g
  · exact absurd (congrArg Prod.snd g) (Nat.succ_ne_self j)
  · exact absurd a3 (not_le.mpr (h2.1 _ g))

/-- The wait after the change: no E launch near it, and enough extra launches. -/
theorem window_gain (hx : readable x t) (hs : ∀ p, steady (x p)) (hα : 0 < (α : ℝ))
    (hΛ : ∀ i, i ∈ Λ ↔ i ∈ Λ' ∧ i < c) (hc : c ∈ Λ')
    (hl : listed x Λ' t (U ++ w₀ :: (V₁ ++ ((c,true),j) :: V₂))) (h0 : w₀.1.1 < c)
    (h0t : w₀.1.2 = true)
    (hf : ¬ failRead α Δ Λ k (removeAt w₀.1 (tstamp x t w₀) x,tstamp x t w₀))
    (hu : tstamp x t w₀ - Δ/2 < tstamp x t ((c,true),j))
    (hlev : level α ((tstamp x t w₀ : ℝ) - tstamp x t ((c,true),j)) ≤
      ((x (c,true) (tstamp x t w₀) : ℝ) - (j + 1)) + ((x (c,false) (tstamp x t w₀) : ℝ) -
        x (c,false) (tstamp x t ((c,true),j)))) (hm : m = k ∨ m = k+1) :
    (∀ w ∈ V₁, w.1.2 = true → w.1.1 < c → ¬ |w.1.1 - k| ≤ 4) ∧
      2/√(α:ℝ) ≤ excess m (V₁.map (tagged c)) := by
  have hq : 0 < √(α:ℝ) := Real.sqrt_pos.mpr hα
  have h1 := List.pairwise_append.1 hl.2
  have h2 := List.pairwise_cons.1 h1.2.1
  have hlt : tstamp x t ((c,true),j) < tstamp x t w₀ :=
    h2.1 _ (List.mem_append_right _ List.mem_cons_self)
  have m0 := ((hl.1 w₀).1 (List.mem_append_right _ List.mem_cons_self)).2
  have m1 := ((hl.1 ((c,true),j)).1 (List.mem_append_right _ (List.mem_cons_of_mem _
    (List.mem_append_right _ List.mem_cons_self)))).2
  have hl' : listed x Λ' t ((U ++ w₀ :: V₁) ++ ((c,true),j) :: V₂) := by
    rw [List.append_assoc, List.cons_append]; exact hl
  have bet (w : SKey) := between (w := w) hx hl
  have tal {p : Tag} (hp : p.1 ∈ Λ') (hne : p ≠ w₀.1) := tally_between hx hl hp hne
  set s := tstamp x t w₀ with hsdef
  set u := tstamp x t ((c,true),j) with hudef
  have rd (p : Tag) (v : Time) : readCount (v,removeAt w₀.1 s x p) = removeAt w₀.1 s x p v :=
    readCount_steady (removed_mono hx m0 p) (removed_steady hs _ _ p) v
  have hsu : s - Δ ≤ u := (tsub_le_tsub_left (half_le_self bot_le) s).trans hu.le
  have clean : ∀ w ∈ V₁, w.1.2 = true → w.1.1 < c → ¬ |w.1.1 - k| ≤ 4 := by
    intro w hw ht hwc hk
    obtain ⟨b1,b2,b3,b4⟩ := (bet w).1 hw
    refine hf ⟨⟨w.1.1,(hΛ _).2 ⟨b1,hwc⟩⟩,Or.inl ⟨hk,?_⟩⟩
    have ew : ((w.1.1,true) : Tag) = w.1 := Prod.ext rfl ht.symm
    change readCount (s-Δ,removeAt w₀.1 s x (w.1.1,true)) ≠
      readCount (s,removeAt w₀.1 s x (w.1.1,true))
    rw [ew, rd, rd]
    have b5 := (hx.1 w.1 hsu).trans b2
    by_cases hp : w₀.1 = w.1
    · have b6 : ¬ s ≤ s - Δ := not_le.mpr (hsu.trans_lt hlt)
      have b7 : w₀.2 < x w.1 s := hp ▸ (hx.2 w₀ m0 s).1 le_rfl
      have b8 : ¬ w₀.2 < x w.1 (s-Δ) := fun h => b6 ((hx.2 w₀ m0 _).2 (hp ▸ h))
      have b9 : w.2 ≠ w₀.2 := fun e => b4 (Prod.ext hp.symm e)
      simp only [removeAt, hp, b6, and_false, ite_false, le_refl, and_self, ite_true]
      omega
    · simp only [removeAt, hp, false_and, ite_false]
      omega
  refine ⟨clean,?_⟩
  have hmc : m ∈ Λ' → m < c → (tally (m,false) V₁ : ℝ) ≤
      (if 1/2 ≤ (α:ℝ) then 0 else (1-α) * ((s:ℝ) - u) + 4/√(α:ℝ)) := by
    intro h3 h4
    have hne : ((m,false) : Tag) ≠ w₀.1 := fun e => by rw [← e] at h0t; cases h0t
    have hno : ¬ noiseRead α Δ m (removeAt w₀.1 s x,s) := fun h =>
      hf ⟨⟨m,(hΛ _).2 ⟨h3,h4⟩⟩,Or.inr ⟨hm,h⟩⟩
    have er (v : Time) : readCount (v,removeAt w₀.1 s x (m,false)) = x (m,false) v := by
      rw [rd]; simp only [removeAt, hne.symm, false_and, ite_false]
    have hle : x (m,false) u ≤ x (m,false) s := hx.1 _ hlt.le
    rw [tal h3 hne, Nat.cast_sub hle]
    unfold noiseRead at hno
    dsimp only at hno
    split_ifs at hno ⊢ with h5
    · rw [er, er, not_not] at hno
      have := hx.1 (m,false) hsu
      have e : x (m,false) u = x (m,false) s := by omega
      rw [e, sub_self]
    · refine noise_ok (hs _) hα hu hlt fun ρ r0 r1 => ?_
      have := not_exists.1 hno ⟨ρ,r0,r1⟩
      rw [er, er] at this
      exact not_lt.mp this
  -- the resting site is a site of the box, or it carries no launch
  have e1 : (tally (c,true) V₁ : ℝ) + tally (c,false) V₁ -
      (if 1/2 ≤ (α:ℝ) then 0 else (1-α) * ((s:ℝ) - u) + 4/√(α:ℝ)) ≤
        excess m (V₁.map (tagged c)) := by
    have a0 : 0 ≤ (if 1/2 ≤ (α:ℝ) then 0 else (1-α) * ((s:ℝ) - u) + 4/√(α:ℝ)) := by
      split_ifs
      · exact le_rfl
      · have a1 : 0 ≤ (1-(α:ℝ)) * ((s:ℝ) - u) := mul_nonneg (by linarith [α.2.2])
          (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hlt.le))
        have a2 : 0 ≤ 4/√(α:ℝ) := by positivity
        linarith
    by_cases hmc' : m < c
    swap
    · linarith [excess_edge (not_lt.mp hmc') V₁]
    have e2 : (tally (m,true) V₁ : ℝ) = 0 := by
      rw [tally_none fun w hw e => clean w hw (by rw [e]) (by rw [e]; exact hmc') (by
        rw [e]; change |m - k| ≤ 4; rw [abs_le]; omega)]
      simp
    have e3 : (tally (m,false) V₁ : ℝ) ≤
        (if 1/2 ≤ (α:ℝ) then 0 else (1-α) * ((s:ℝ) - u) + 4/√(α:ℝ)) := by
      by_cases h3 : m ∈ Λ'
      · exact hmc h3 hmc'
      · have : tally (m,false) V₁ = 0 := by
          rw [tally, List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro w hw hh
          have := ((bet w).1 hw).1
          rw [of_decide_eq_true hh] at this
          exact h3 this
        rw [this, Nat.cast_zero]
        exact a0
    linarith [excess_ge hmc' V₁]
  have hcne (e : Bool) : ((c,e) : Tag) ≠ w₀.1 := fun h => by rw [← h] at h0; exact lt_irrefl _ h0
  have e4 : (x (c,true) s : ℝ) - (j+1) ≤ tally (c,true) V₁ := by
    have a1 : x (c,true) u ≤ j + 1 := count_le hx hc hl'
    rw [tal hc (hcne true), Nat.cast_sub (hx.1 _ hlt.le)]
    have : (x (c,true) u : ℝ) ≤ j + 1 := by exact_mod_cast a1
    linarith
  have e5 : (tally (c,false) V₁ : ℝ) = x (c,false) s - x (c,false) u := by
    rw [tal hc (hcne false), Nat.cast_sub (hx.1 _ hlt.le)]
  refine le_trans ?_ e1
  rw [e5]
  unfold level at hlev
  split_ifs at hlev ⊢ with h5
  · have a1 : 1/2 ≤ √(α:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
    have a2 : 2/√(α:ℝ) ≤ 4 := by rw [div_le_iff₀ hq]; linarith
    linarith
  · have a1 : 6/√(α:ℝ) = 2/√(α:ℝ) + 4/√(α:ℝ) := by ring
    linarith

end NearTie

end TetrominoDeposition.Mix
