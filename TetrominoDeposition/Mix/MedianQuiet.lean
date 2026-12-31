/-
Le Chen. Proof of L:power-range-tests on the clocks: over a
sticky time of at most two the paths that stay are quiet at all sites, but for an
exponentially small probability that is the same for all fractions. Book, Chapter 14, Step 2.
-/
module

public import TetrominoDeposition.Mix.MedianLeaf
public import TetrominoDeposition.Mix.MedianClock
public import TetrominoDeposition.Mix.RedrawClosure
public import TetrominoDeposition.Mix.Bridge
public import TetrominoDeposition.Cell.SpatialUnion
public import TetrominoDeposition.Cell.StripSites

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Mix

open Ages Graphical Cell Cell.Chord Bridge

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

lemma quiet_number {e y : ℝ} (hy : 1 ≤ y) (he : 2 ≤ e) :
    Real.exp (3 - e*y) * y^2 ≤ Real.exp (5 - e) := by
  have h1 : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  calc Real.exp (3-e*y) * y^2 ≤ Real.exp (3-e*y) * (Real.exp y)^2 := by gcongr
    _ = Real.exp (3-e*y+2*y) := by rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)

/-- The noise of some site is large, with an allowance that grows with the distance from c. -/
theorem quiet_sites {A B : Time} (hAB : A ≤ B) (hB : (B:ℝ) - A ≤ 2) {e J : ℝ} (he : 2 ≤ e)
    (hJ : 0 < J) (c : ℝ) :
    X.law.real {ω | ∃ x : ℤ, ∃ v ∈ Icc A B, e*(1+|(x:ℝ)-c|/J) < |sNoise X ω x B - sNoise X ω x v|} ≤
      8*(J+2)*Real.exp (5-e) := by
  let L : ℤ → ℝ → Set S := fun x a => {ω | ∃ v ∈ Icc A B, a < |sNoise X ω x B - sNoise X ω x v|}
  have hL (x : ℤ) (i : ℕ) : X.law.real (L x (e*((i:ℝ)+1))) ≤ 2*Real.exp (3-e*((i:ℝ)+1)) := by
    have h := still_prob (noise_law X).toStickyNoise hAB x (e*((i:ℝ)+1))
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans ?_
    rw [ENNReal.toReal_ofReal (by positivity)]
    have : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have := Real.exp_pos 1
    gcongr
    nlinarith
  let I : ℝ → Finset ℤ := fun a => Finset.Icc ⌊a⌋ ⌊a+J⌋
  have hI (a : ℝ) : ((I a).card:ℝ) ≤ J+2 := strip_sites hJ.le a
  let F : ℕ → ℝ → Set S := fun i a => ⋃ x ∈ I a, L x (e*((i:ℝ)+1))
  have hF (i : ℕ) (a : ℝ) : X.law.real (F i a) * ((i:ℝ)+1)^2 ≤ (J+2)*(2*Real.exp (5-e)) := by
    have h1 : X.law.real (F i a) ≤ (I a).card * (2*Real.exp (3-e*((i:ℝ)+1))) := by
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      rw [← nsmul_eq_mul,← Finset.sum_const]
      exact Finset.sum_le_sum fun x _ => hL x i
    have h2 := quiet_number (y := (i:ℝ)+1) (by simp) he
    calc _ ≤ (I a).card * (2*Real.exp (3-e*((i:ℝ)+1))) * ((i:ℝ)+1)^2 := by gcongr
      _ = (I a).card * (2*(Real.exp (3-e*((i:ℝ)+1)) * ((i:ℝ)+1)^2)) := by ring
      _ ≤ _ := by gcongr; exact hI a
  let G : ℕ → Set S := fun i => F i (c+i*J) ∪ F i (c-((i:ℝ)+1)*J)
  have hG (i : ℕ) : X.law.real (G i)*((i:ℝ)+1)^2 ≤ 2*((J+2)*(2*Real.exp (5-e))) := by
    refine (mul_le_mul_of_nonneg_right (measureReal_union_le _ _) (sq_nonneg _)).trans ?_
    rw [add_mul,two_mul]
    exact add_le_add (hF i _) (hF i _)
  refine (measureReal_mono ?_).trans ((square_union G (by positivity) hG).trans_eq (by ring))
  rintro ω ⟨x,v,hv,h⟩
  obtain ⟨i,hi,hi'⟩ := spatial_index hJ (le_refl |(x:ℝ)-c|)
  have hl : ω ∈ L x (e*((i:ℝ)+1)) :=
    ⟨v,hv,(mul_le_mul_of_nonneg_left hi (by linarith)).trans_lt h⟩
  have mem {a : ℝ} (ha : (x:ℝ) ∈ Icc a (a+J)) : x ∈ I a := Finset.mem_Icc.mpr
    ⟨by simpa only [Int.floor_intCast] using Int.floor_mono ha.1,Int.le_floor.mpr ha.2⟩
  exact mem_iUnion.mpr ⟨i,hi'.imp (fun k => mem_biUnion (mem k) hl) fun k => mem_biUnion (mem k) hl⟩

/-- The last step of the dyadic induction on the clocks. -/
theorem leaf_clock {t s d : Time} {ν J w e V : ℝ} (hs : X.α * (s:ℝ) ≤ 2) (hν : |ν| ≤ X.α)
    (hJ : 2 ≤ J) (hV : X.speed w ≤ V) (hV0 : 0 ≤ V) (he : 8 + 4*V ≤ e) :
    X.law.real (intervalFailure X.N X.B (gear X) d ν J (w/X.d) (e/X.d) t s) ≤
      X.law.real (spatialFailure X.N X.B (gear X) d ν J (w/X.d) (e/X.d) t s) +
        8*(J+2)*Real.exp (5-e/4) := by
  have hd := unit_pos X
  have hp : (0:ℝ) < X.α := X.pos
  let A := (clock X).symm t
  let B := (clock X).symm (t+s)
  have hAB : A ≤ B := (clock X).symm.monotone le_self_add
  have cA : clock X A = t := (clock X).apply_symm_apply t
  have cB : clock X B = t+s := (clock X).apply_symm_apply (t+s)
  have back (l : Time) : (((clock X).symm l : Time):ℝ) = X.α * l := by
    have := clock_coe X ((clock X).symm l)
    rw [(clock X).apply_symm_apply] at this
    rw [this]; field_simp
  have hB : (B:ℝ) - A ≤ 2 := by
    rw [back, back, NNReal.coe_add]; linarith
  have h := quiet_sites X hAB hB (e := e/4) (by linarith) (by linarith : 0 < J)
    (ν*((d:ℝ)-((t+s:Time):ℝ)))
  refine le_trans (real_event_le ?_) ((measureReal_union_le _ _).trans (add_le_add_right h _))
  filter_upwards [search_event X.clocks.1] with ω hn hfail
  by_contra hb
  obtain ⟨hb1,hb2⟩ := not_or.mp hb
  refine hfail (leaf_quiet hn.1 hn.2 ?_ (div_nonneg (by linarith) hd.le) hJ ?_ (not_not.mp hb1))
  · exact (mul_le_mul_of_nonneg_right hν s.coe_nonneg).trans hs
  intro x u l hu hul hl
  obtain ⟨k,hk,hk'⟩ := stay_plain (b := X.B ω) (κ := slip X) hn.1.1 hul x hd.le
  refine ⟨k,hk,?_⟩
  have small (l : Time) (h1 : t ≤ l) (h2 : l ≤ t+s) :
      |Bridge.plain X.d (slip X) (X.N ω) (X.B ω) x (t+s) -
        Bridge.plain X.d (slip X) (X.N ω) (X.B ω) x l| ≤
        e/4*(1+|relativeSite d ν (t+s) x|/J) := by
    by_contra! hc
    refine hb2 ⟨x,(clock X).symm l,⟨(clock X).symm.monotone h1,(clock X).symm.monotone h2⟩,?_⟩
    rw [sNoise_eq]
    simp only [B, (clock X).apply_symm_apply]
    exact hc
  have h1 := abs_le.mp (small u hu (hul.trans hl))
  have h2 := abs_le.mp (small l (hu.trans hul) hl)
  have hr : 0 ≤ |relativeSite d ν (t+s) x|/J := by positivity
  have hg : ((l:ℝ)-u) * gear X (w/X.d) = (X.α*((l:ℝ)-u)*X.speed w + slip X*((l:ℝ)-u))/X.d := by
    simp only [gear, Units.back, mul_div_cancel₀ _ hd.ne', slip]
    ring
  have hul' : (0:ℝ) ≤ (l:ℝ)-u := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hul)
  have hls : (l:ℝ)-u ≤ s := by
    have a1 : (l:ℝ) ≤ ((t+s:Time):ℝ) := hl
    have a2 : (t:ℝ) ≤ u := hu
    rw [NNReal.coe_add] at a1
    linarith
  have hsp : X.α*((l:ℝ)-u)*X.speed w ≤ 2*V := by
    have a1 : X.α*((l:ℝ)-u) ≤ 2 := (mul_le_mul_of_nonneg_left hls hp.le).trans hs
    exact (mul_le_mul_of_nonneg_left hV (by positivity)).trans (mul_le_mul_of_nonneg_right a1 hV0)
  rw [hg, div_mul_eq_mul_div, ← sub_div, div_le_iff₀ hd]
  nlinarith [mul_nonneg (show 0 ≤ e by linarith) hr]

end TetrominoDeposition.Mix
