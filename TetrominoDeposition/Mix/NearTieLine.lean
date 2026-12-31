/-
Le Chen. L:mix-n-g02 from boxes to the line: a meeting near the price
gives a change of colour in every large box, and a failed wait in infinitely many boxes is a
rough touch. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.NearTieDrop
public import TetrominoDeposition.Mix.SetGainSplitTarget
public import TetrominoDeposition.Cell.PricesWaitPay

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace TetrominoDeposition.Mix

open Graphical
open Cell Cell.IncrementPrices Cell.Competition
open Ages (Diagram)

namespace NearTie

open scoped Classical

variable {α : unitInterval} {b g : ℝ} {r s t Δ : Time} {y a i j : ℤ} {n : Counts} {M : Bits}

/-! ### A meeting gives a change -/

/-- A common best site at r and a gap near the price: every large box has the change after r. -/
lemma change_in_boxes (hn : good n) (hy : 1 ≤ y) (hr : r ≤ t) (h0 : Through n M 0 r t 0 j)
    (h1 : Through n M 0 r t y j)
    (hg : |lineScore n (marks M) 0 (initialWindow t) .output 0 -
      (lineScore n (marks M) y (initialWindow t) .output 0 + b)| ≤ g) :
    ∀ᶠ q : ℕ in atTop, ∃ p, isChange (Finset.Icc (-q : ℤ) q) y b g r t n M p := by
  have hq : Tendsto (fun q : ℕ => Finset.Icc (-q : ℤ) q) atTop atTop := Finset.tendsto_Icc_neg
  filter_upwards [hq.eventually (together_of_through hn hr h0 h1),
    hq.eventually (eventually_flow hn (bot_le : (0:Time) ≤ t) 0),
    hq.eventually (eventually_flow hn (bot_le : (0:Time) ≤ t) y)] with q h h₀ h₁
  obtain ⟨J,hJ,_⟩ := schedule_exists hn.1 r t (Finset.Icc (-q : ℤ) q)
  obtain ⟨K,hK,_⟩ := schedule_exists hn.1 0 r (Finset.Icc (-q : ℤ) q)
  obtain ⟨C,z',D,e,ht⟩ := change_exists (b := b) hy (crossed_of_together hy (h J K hJ hK))
  obtain ⟨U,W,rfl,eU,eW⟩ := List.map_eq_append_iff.1 e
  obtain ⟨z,V,rfl,ez,eV⟩ := List.map_eq_cons_iff.1 eW
  have hs := schedule_join hn.1 hr hJ hK
  rw [List.append_assoc, List.cons_append] at hs
  have el : letters M (V ++ K) = D ++ letters M K := by
    rw [Competition.letters, List.map_append]; exact congrArg (· ++ _) eV
  refine ⟨(U,z,V ++ K),hs,⟨?_,?_⟩,(hJ.valid hn.1 (List.mem_append_right _ List.mem_cons_self)).1.1⟩
  · change changes y b (letters M U) (z.1,M z) (letters M (V ++ K))
    rw [el, show letters M U = C from eU, show (z.1,M z) = z' from ez]
    exact ht
  · change |flat (letters M U ++ (z.1,M z)::letters M (V ++ K)) 0 -
      (flat (letters M U ++ (z.1,M z)::letters M (V ++ K)) y + b)| ≤ g
    rw [← letters_split M (U,z,V ++ K)]
    unfold flat
    rw [hs.flow_eq hn M]
    have g₀ := affine_height hn (marks M) t 0 0
    have g₁ := affine_height hn (marks M) t y 0
    rw [zero_mul, sub_zero] at g₀ g₁
    have k₀ : flow realStep (columns n (Finset.Icc (-q : ℤ) q)) (marks M) 0
        (fun j => 0*(j:ℝ)) t 0 = _ := (h₀ M fun j => 0*(j:ℝ)).symm.trans g₀
    have k₁ : flow realStep (columns n (Finset.Icc (-q : ℤ) q)) (marks M) 0
        (fun j => 0*(j:ℝ)) t y = _ := (h₁ M fun j => 0*(j:ℝ)).symm.trans g₁
    rw [k₀, k₁]
    exact hg

/-! ### The failure on the line -/

/-- The failed wait at the change on the line, at the physical time s. -/
def lineFail (α : unitInterval) (n : Counts) (M : Bits) (t s : Time) (y a : ℤ) (g : ℝ)
    (Δ : Time) : Prop :=
  let k := IncrementSupply.cut n (marks M) t s y a
  IncrementSupply.Contact n (marks M) t s y a
    (g + |IncrementSupply.rest n (marks M) s k - IncrementSupply.rest n (marks M) s (k+1)|) ∧
  ∃ Λ, failRead α Δ Λ k (fieldOf n M,s)

lemma box_flat (hn : good n) (M : Bits) (s : Time) (j : ℤ) :
    ∀ᶠ q : ℕ in atTop, ∀ V, listed (fieldOf n M) (Finset.Icc (-q : ℤ) q) s V →
      flat (sletters V) j = IncrementSupply.rest n (marks M) s j := by
  have hflat : (fun j : ℤ => 0*(j:ℝ)) = Cell.Competition.flat := by
    funext j; simp [Cell.Competition.flat]
  filter_upwards [box_rest hn M s j] with q h V hV
  rw [← h V hV, NearTie.flat, hflat]

theorem fail_line (hn : good n) (hst : s ≤ t) (hy : 1 ≤ y)
    (h : ∃ᶠ q : ℕ in atTop,
      failTie α (Finset.Icc (-q : ℤ) q) y (a:ℝ) g Δ t (fieldOf n M) s) :
    lineFail α n M t s y a g Δ := by
  obtain ⟨k,hk⟩ : ∃ k, k = IncrementSupply.cut n (marks M) t s y a := ⟨_,rfl⟩
  obtain ⟨q,⟨p,hs,hnear,hf⟩,⟨p',hp',hj,hc⟩,h₁,h₂,g₀,g₁⟩ :=
    (h.and_eventually ((field_race hn hst M y hy a).and ((box_flat hn M s k).and
      ((box_flat hn M s (k+1)).and ((box_flat hn M t 0).and (box_flat hn M t y)))))).exists
  have eΛ : Finset.Ico (-q : ℤ) (q+1) = Finset.Icc (-q : ℤ) q := by
    ext i; rw [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [eΛ] at hp'
  -- the two splits agree
  have ep : p = p' := by
    have e := hs.1.unique hp'.1
    have f : p.1 = p'.1 := by
      have g₁ : (p.1 ++ p.2).filter (fun w => decide (s < tstamp (fieldOf n M) t w)) = p.1 := by
        rw [List.filter_append, List.filter_eq_self.2 fun w hw => decide_eq_true (hs.2.1 w hw),
          List.filter_eq_nil_iff.2 fun w hw => by simpa using (hs.2.2 w hw).le, List.append_nil]
      have g₂ : (p'.1 ++ p'.2).filter (fun w => decide (s < tstamp (fieldOf n M) t w)) = p'.1 := by
        rw [List.filter_append, List.filter_eq_self.2 fun w hw => decide_eq_true (hp'.2.1 w hw),
          List.filter_eq_nil_iff.2 fun w hw => by simpa using hp'.2.2 w hw, List.append_nil]
      rw [← g₁, ← g₂, e]
    refine Prod.ext f ?_
    rw [f] at e
    exact List.append_cancel_left e
  subst ep
  have hV : ∃ V, listed (fieldOf n M) (Finset.Icc (-q : ℤ) q) s V ∧ sletters V = sletters p.2 := by
    obtain ⟨J,hJ,_⟩ := schedule_exists hn.1 s t (Finset.Icc (-q : ℤ) q)
    obtain ⟨K,hK,hf⟩ := fsplit_of_schedule hn.1 hst M hJ
    refine ⟨_,listed_of_schedule hn.1 M hK,?_⟩
    rw [sletters_key, ← hf.unique hp', sletters_key]
  obtain ⟨V,hV,eV⟩ := hV
  have hz : (a:ℝ) - 0*(y:ℝ) = a := by ring
  rw [hz] at hj
  have hcut : oldCut y (a:ℝ) (sletters p.1) = k := by
    rw [hk, ← hc, cutOf, hz, oldCut]
  have eT : sletters (p.1 ++ p.2) = sletters p.1 ++ sletters p.2 := List.map_append
  have f0 := g₀ _ hs.1
  have f1 := g₁ _ hs.1
  have f2 := h₁ V hV
  have f3 := h₂ V hV
  rw [eT] at f0 f1
  rw [eV] at f2 f3
  rw [closeWord] at hnear
  dsimp only at hnear
  rw [hcut, hj, f0, f1, f2, f3] at hnear
  have eb : max (IncrementSupply.rest n (marks M) t 0) (IncrementSupply.rest n (marks M) t y + a) =
      IncrementSupply.best n (marks M) t y a := by
    rw [IncrementSupply.best, add_comm (a:ℝ)]; rfl
  rw [eb] at hnear
  rw [hcut] at hf
  unfold lineFail
  dsimp only
  rw [← hk]
  refine ⟨?_,_,hf⟩
  unfold IncrementSupply.Contact
  dsimp only
  rw [← hk]
  exact hnear

/-! ### The rough touch -/

variable {S : Type*} [MeasurableSpace S] (X : Diagram S) {ω : S} {κ T ρ : ℝ} {m : ℕ}

lemma unit_pos : 0 < X.d := Real.sqrt_pos.2 X.pos

lemma physical_cast {u : ℝ} (hu : 0 ≤ u) : (X.physical u : ℝ) = u / X.α :=
  Real.coe_toNNReal _ (div_nonneg hu X.pos.le)

lemma back_physical {u : ℝ} (hu : 0 ≤ u) : (X.α : ℝ) * X.physical u = u := by
  rw [physical_cast X hu, mul_div_cancel₀ _ X.pos.ne']

lemma flat_score (T : ℝ) (y : ℤ) (ω : S) : X.score 0 T 0 y ω = X.d *
    lineScore (X.N ω) (marks (X.B ω)) y (initialWindow (X.physical T)) .output 0 -
      X.drift * T := by
  have hw : X.slab 0 T = initialWindow (X.physical T) := by
    apply Subtype.ext
    simp [Diagram.slab, moveWindow, initialWindow, Diagram.physical]
  rw [Diagram.score, hw, zero_div]

lemma physical_sub {u v : ℝ} (hv : 0 ≤ v) (h : v ≤ u) :
    X.physical (u - v) = X.physical u - X.physical v := by
  have h1 : X.physical v ≤ X.physical u :=
    Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right h X.pos.le)
  apply NNReal.coe_injective
  rw [NNReal.coe_sub h1, physical_cast X (sub_nonneg.mpr h), physical_cast X hv,
    physical_cast X (hv.trans h), sub_div]

lemma noise_fails (hn : regular (X.N ω)) (hκ : 0 < κ) (hr : κ ≤ ρ)
    (h : noiseRead X.α (X.physical κ) i (fieldOf (X.N ω) (X.B ω),X.physical ρ)) :
    ω ∈ noiseFails X κ ρ i := by
  have rd (v : Time) : readCount (v,fieldOf (X.N ω) (X.B ω) (i,false)) =
      stream false (X.N ω) (X.B ω) i v :=
    readCount_steady ((field_readable hn (X.B ω) v).1 _) (field_steady hn (X.B ω) _) v
  unfold noiseRead at h
  dsimp only at h
  unfold noiseFails
  split_ifs at h ⊢ with h5
  · rw [rd, rd, ← physical_sub X hκ.le hr] at h
    exact h
  · obtain ⟨⟨q,q0,q1⟩,h⟩ := h
    dsimp only at h
    have q0' : (0:ℝ) ≤ q := by exact_mod_cast q0
    have q1' : (q:ℝ) ≤ 1 := by exact_mod_cast q1
    have hw : (q:ℝ)*(κ/2) ≤ κ/2 := by nlinarith
    have hw0 : 0 ≤ (q:ℝ)*(κ/2) := by positivity
    let v : Time := ⟨ρ - q*(κ/2),by linarith⟩
    have ev : X.physical ρ - (q:ℝ).toNNReal*(X.physical κ/2) = X.physical v := by
      have e1 : (q:ℝ).toNNReal*(X.physical κ/2) = X.physical (q*(κ/2)) := by
        apply NNReal.coe_injective
        rw [NNReal.coe_mul, Real.coe_toNNReal _ q0', NNReal.coe_div, physical_cast X hκ.le,
          physical_cast X hw0]
        push_cast; ring
      rw [e1, ← physical_sub X hw0 (by linarith)]
      rfl
    refine ⟨v,?_,?_,?_⟩
    · change ρ - κ/2 ≤ ρ - q*(κ/2); linarith
    · change ρ - q*(κ/2) ≤ ρ; linarith
    · rw [rd, rd, ev, physical_cast X hκ.le] at h
      have hv : (v:ℝ) = ρ - q*(κ/2) := rfl
      have e2 : sNoise X ω i ρ.toNNReal - sNoise X ω i v =
          √(X.α:ℝ) * ((stream false (X.N ω) (X.B ω) i (X.physical ρ) : ℝ) -
            stream false (X.N ω) (X.B ω) i (X.physical v)) -
              √(X.α:ℝ) * (1-X.α) * ((q:ℝ) * (κ/X.α/2)) := by
        rw [sNoise, sNoise, Real.coe_toNNReal _ (hκ.le.trans hr), Diagram.drift, Diagram.d, hv]
        ring
      rw [e2]
      exact h

/-- A failure on the line is a rough touch. -/
theorem rough_of_fail (hn : regular (X.N ω)) (hκ : 0 < κ) (hr : κ ≤ ρ)
    (h : lineFail X.α (X.N ω) (X.B ω) (X.physical T) (X.physical ρ) m a (1/√(X.α:ℝ))
      (X.physical κ)) : ω ∈ roughTouch X κ T ρ m a := by
  have hd := unit_pos X
  have hρ : 0 ≤ ρ := hκ.le.trans hr
  obtain ⟨h1,Λ,i,h2⟩ := h
  have rd (v : Time) : readCount (v,fieldOf (X.N ω) (X.B ω) (i.1,true)) =
      stream true (X.N ω) (X.B ω) i.1 v :=
    readCount_steady ((field_readable hn (X.B ω) v).1 _) (field_steady hn (X.B ω) _) v
  constructor
  · rcases h2 with ⟨h3,h4⟩|⟨h3,h4⟩
    · refine Or.inl ⟨i.1,h3,?_⟩
      dsimp only at h4
      rw [rd, rd, ← physical_sub X hκ.le hr] at h4
      change stream true (X.N ω) (X.B ω) i.1 (X.physical ((ρ-κ).toNNReal : ℝ)) ≠
        stream true (X.N ω) (X.B ω) i.1 (X.physical (ρ.toNNReal : ℝ))
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr hr), Real.coe_toNNReal _ hρ]
      exact h4
    · have h5 := noise_fails X hn hκ hr h4
      rcases h3 with h3|h3
      · rw [h3] at h5; exact Or.inr (Or.inl h5)
      · rw [h3] at h5; exact Or.inr (Or.inr h5)
  · change IncrementSupply.Contact _ _ _ _ _ _ _
    have e : (1 + |X.score 0 ρ 0 (touchCut X T ρ m a ω) ω -
        X.score 0 ρ 0 (touchCut X T ρ m a ω + 1) ω|) / X.d = 1/√(X.α:ℝ) +
        |IncrementSupply.rest (X.N ω) (marks (X.B ω)) (X.physical ρ) (touchCut X T ρ m a ω) -
          IncrementSupply.rest (X.N ω) (marks (X.B ω)) (X.physical ρ)
            (touchCut X T ρ m a ω + 1)| := by
      rw [flat_score, flat_score, sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_pos hd,
        add_div, mul_div_cancel_left₀ _ hd.ne']
      rfl
    rw [e]
    exact h1

/-- A meeting near the price gives the change in every large box. -/
theorem change_of_meeting (hn : good (X.N ω)) (hT : 0 ≤ T) (hm : 1 ≤ m)
    (h : ω ∈ meetNear X T m a) :
    ∀ᶠ q : ℕ in atTop, ∃ p, isChange (Finset.Icc (-q : ℤ) q) m (a:ℝ) (1/√(X.α:ℝ))
      (X.physical (T/2)) (X.physical T) (X.N ω) (X.B ω) p := by
  have hd := unit_pos X
  obtain ⟨⟨j,u,v,⟨k,hk,rfl⟩,⟨l,hl,rfl⟩,h1,h2⟩,h3⟩ := h
  have e2 : (X.slab (T/2) (T/2)).val.2 = X.physical T := by
    change X.physical (T/2) + X.physical (T/2) = X.physical T
    apply NNReal.coe_injective
    rw [NNReal.coe_add, physical_cast X (by linarith), physical_cast X hT, ← add_div, add_halves]
  have e1 : (X.slab (T/2) (T/2)).val.1 = X.physical (T/2) := by
    simp [Diagram.slab, moveWindow, initialWindow]
  have hr : X.physical (T/2) ≤ X.physical T :=
    Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right (by linarith) X.pos.le)
  have hh (w : Time) (z : ℤ) : flow realStep (X.N ω) (marks (X.B ω)) 0 (initialLine 0) w z =
      lineScore (X.N ω) (marks (X.B ω)) z (initialWindow w) .output 0 := by
    have := affine_height hn (marks (X.B ω)) w z 0
    rw [zero_mul, sub_zero] at this
    exact this
  have thr (z : ℤ) (k : ℤ)
      (hk : passage (X.N ω) (marks (X.B ω)) (X.slab (T/2) (T/2)).val.1
        (X.slab (T/2) (T/2)).val.2 j z = ↑k)
      (h1 : X.score 0 T 0 z ω = X.score 0 (T/2) 0 j ω +
        (X.d * k - X.drift * (T/2) + 0 * ((j:ℝ) - z))) :
      Through (X.N ω) (X.B ω) 0 (X.physical (T/2)) (X.physical T) z j := by
    refine ⟨k,by rw [← e1, ← e2]; exact hk,?_⟩
    rw [hh, hh]
    rw [flat_score, flat_score] at h1
    refine mul_left_cancel₀ hd.ne' ?_
    linarith
  refine change_in_boxes hn (by exact_mod_cast hm) hr (thr 0 k hk (by exact_mod_cast h1))
    (thr m l hl (by exact_mod_cast h2)) ?_
  have h3 : |priceGap X T m ω - X.d * a| ≤ 1 := h3
  rw [priceGap, flat_score, flat_score] at h3
  rw [show (1:ℝ)/√(X.α:ℝ) = 1/X.d from rfl, le_div_iff₀ hd]
  refine le_trans (le_of_eq ?_) h3
  rw [← abs_of_pos hd, ← abs_mul, abs_of_pos hd]
  congr 1
  ring

end NearTie

end TetrominoDeposition.Mix
