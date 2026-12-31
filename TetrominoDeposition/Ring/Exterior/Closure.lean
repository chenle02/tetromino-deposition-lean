/-
Le Chen. Fixing the exterior (row 4, unit 4D): L:rc-four on m successive windows, the mass of
the good exteriors, and the two exterior bounds of 4E for every family with the same exterior
letters. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Exterior.Target
public import TetrominoDeposition.Ring.Exterior.MergeLaw
public import TetrominoDeposition.Ring.Exterior.Windows
public import TetrominoDeposition.Ring.Exterior.Mass
public import TetrominoDeposition.Ring.Exterior.Pieces
public import TetrominoDeposition.Ring.Exterior.Marked
public import TetrominoDeposition.Ring.FourSites.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Ring

open Graphical Confined Lift FourCover Crossing Returns Exterior

/-- Impose 4B on the windows (kh,(k+1)h], k < m, with the four marked lifts.
The joint event reads (0,r]; the m readers are independent (disjoint time
regions, Cell.freshRegions), so it has probability at least p_G. The merge
law and the Fubini step give the mass of the good exteriors. On the event,
cutting at the window ends adds the window bounds, and exterior traces of
any family with the same exterior letters are traces of the duplicated word
between cuts at the same times. -/
theorem exteriorBound.{u} : ExteriorBound.{u} := by
  classical
  intro α ha
  obtain ⟨exist, four⟩ := fourSitesBound.{u} α ha
  refine ⟨exist, ?_⟩
  intro B t₀ a R A c hr hA hc δ t₁ p hδ hp Cj pj hCj hpj
  obtain ⟨M, K₀, C₄, S₄, hM, hK₀, hC₄, hS₄t₀, hS₄t₁, hfour⟩ :=
    four B t₀ a R A c hr hA hc δ t₁ p hδ hp Cj pj hCj hpj
  obtain ⟨S₃, -, -, hSB⟩ := large_scale hr t₁
  refine ⟨M, K₀, max C₄ 64, max S₄ S₃, hM, hK₀,
    le_trans (by norm_num) (le_max_right C₄ 64),
    hS₄t₀.trans (le_max_left _ _), hS₄t₁.trans (le_max_left _ _), ?_⟩
  intro Ω _ P _ N K hm v hpen hshort hjoin X h hS b L _ hL m hm1 r pG
  have hb2 : 2 ≤ b := hSB _ ((le_max_right _ _).trans hS)
  have hb0 : 0 < b := by linarith
  have hW : 4 ≤ b^2 := by nlinarith
  have hWpos : 0 < b^2 := by linarith
  have hL4 : C₄ * b^2 ≤ L := (mul_le_mul_of_nonneg_right (le_max_left C₄ 64) hWpos.le).trans hL
  have hL64 : 64 * b^2 ≤ L :=
    (mul_le_mul_of_nonneg_right (le_max_right C₄ 64) hWpos.le).trans hL
  have hL64' : 64 ≤ L := by
    have : (64:ℝ) ≤ L := by nlinarith
    exact_mod_cast this
  -- the four marked lifts
  let x : Fin 4 → ℤ := ![((L/4 : ℕ) : ℤ), ((3*L/4 : ℕ) : ℤ), ((L/4 : ℕ) : ℤ) + L,
    ((3*L/4 : ℕ) : ℤ) + L]
  have hxm : ∀ i, x i ∈ marked L := by
    intro i
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hmx : ∀ z ∈ marked L, ∃ i, x i = z := by
    intro z hz
    rcases hz with rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  -- 4B on each window
  have hSj : ∀ j : ℕ, S₄ ≤ ((tm h (j+1) : Time) : ℝ) - tm h j := by
    intro j
    rw [tm_sub]
    exact (le_max_left _ _).trans hS
  have hLj : ∀ j : ℕ, C₄ * B (((tm h (j+1) : Time) : ℝ) - tm h j) ^ 2 ≤ L := by
    intro j
    rw [tm_sub]
    exact hL4
  have hwin := fun j : Fin m => hfour Ω P N K hm hpen hshort hjoin (tm h j) (tm h (j+1))
    (tm_mono h (Nat.le_succ _)) (hSj j) L (hLj j) x
  simp only [tm_sub] at hwin
  choose G hGE hGm hGp hdet using hwin
  choose E hEm hEeq using hGE
  obtain ⟨Eall, hEall⟩ : ∃ E' : Set (Cell.Observation → ℕ),
      E' = ⋂ j : Fin m, trim (tm h j) (tm h (j+1)) ⁻¹' E j := ⟨_, rfl⟩
  have hEallm : MeasurableSet Eall := by
    rw [hEall]
    exact MeasurableSet.iInter fun j => trim_meas _ _ (hEm j)
  have hmemG : ∀ Y, ringData L univ 0 r Y ∈ Eall ↔ ∀ j : Fin m, Y ∈ G j := by
    intro Y
    rw [hEall]
    simp only [mem_iInter, mem_preimage]
    refine forall_congr' fun j => ?_
    have ht : tm h (j+1) ≤ r := tm_mono h (Nat.succ_le_of_lt j.isLt)
    rw [hEeq j]
    show _ ↔ ringData L univ (tm h j) (tm h (j+1)) Y ∈ E j
    rw [ringData_trim L ht Y]
  have hpG : 0 ≤ pG := (Real.exp_pos _).le
  -- the probability of the joint event
  have hprob : pG ≤ P.real {ω | ringData L univ 0 r (Cell.fieldOf (N ω) (K ω)) ∈ Eall} := by
    have hset : {ω | ringData L univ 0 r (Cell.fieldOf (N ω) (K ω)) ∈ Eall} =
        {ω | ∀ j : Fin m, ringData L univ (tm h j) (tm h (j+1))
          (Cell.fieldOf (N ω) (K ω)) ∈ E j} := by
      ext ω
      simp only [mem_ofPred_eq]
      rw [hmemG]
      refine forall_congr' fun j => ?_
      rw [hEeq j]
      rfl
    rw [hset, windows_prod hm L h m E hEm]
    refine le_trans ?_ (prod_exp_le (C₄ * L / b^2) _ fun j => ?_)
    · refine Real.exp_le_exp.mpr ?_
      have hq : 0 ≤ (m:ℝ) * L / b^2 := by positivity
      have e1 : (m:ℝ) * (C₄ * L / b^2) = C₄ * ((m:ℝ) * L / b^2) := by ring
      have e2 : max C₄ 64 * m * L / b^2 = max C₄ 64 * ((m:ℝ) * L / b^2) := by ring
      have := mul_le_mul_of_nonneg_right (le_max_left C₄ 64) hq
      change -(max C₄ 64 * m * L / b^2) ≤ -((m:ℝ) * (C₄ * L / b^2))
      rw [e1, e2]
      linarith
    · have := hGp j
      rw [hEeq j] at this
      exact this
  refine ⟨{Y | ringData L univ 0 r Y ∈ Eall}, ⟨Eall, hEallm, rfl⟩,
    ringData_meas L univ 0 r hEallm, hprob, (good_mass hm L 0 r Eall hEallm hpG hprob).1,
    (good_mass hm L 0 r Eall hEallm hpG hprob).2, ?_⟩
  -- the deterministic part
  intro n kb hn hG d
  have hGj : ∀ j : Fin m, Cell.fieldOf n kb ∈ G j := (hmemG _).mp hG
  have hd : ∀ s t : Time, s ≤ t → d s <+: d t := prefix_double (prefix_word L hn kb)
  have hd0 : d 0 = [] := by
    simp [d, word, total, sites, (hn _).1, doubled]
  have cd : ∀ T, ∀ a ∈ d T, isCell a.2 := by
    intro T a ha
    simp only [d, doubled, List.mem_flatMap, word, List.mem_map, List.mem_range] at ha
    obtain ⟨b', ⟨i, -, rfl⟩, hb'⟩ := ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with rfl | rfl <;> exact ⟨_, rfl⟩
  have hr : ((r : Time) : ℝ) = m * h := tm_coe h m
  refine ⟨?_, ?_⟩
  · intro x' y q V ht
    rw [hd0, List.length_nil, List.drop_zero] at ht
    have := full_windows d hd hd0 h (v * h - δ * b) m
      (fun k hk => (hdet ⟨k, hk⟩ n kb hn (hGj _)).1) m le_rfl x' y q V ht
    rw [hr]
    linarith
  intro w hw hpart
  have hwp : ∀ s t : Time, s ≤ t → t ≤ r → w s <+: w t := hw.2.1
  have cw : ∀ a ∈ w r, isCell a.2 := hw.2.2.1
  refine ⟨?_, ?_⟩
  · intro a' b' hab hb i j hij hi hj x' y q V hV ht
    obtain ⟨i', j', hij', hi', hj', htr⟩ :=
      trace_transfer hwp hd hpart cw cd hab hb hij hi hj
    have hbd := bound_windows d hd hd0 h v (1 / (4 * b)) (M * b)
      (div_nonneg zero_le_one (by linarith)) (mul_nonneg hM hb0.le) m
      (fun k hk => (hdet ⟨k, hk⟩ n kb hn (hGj _)).2.1) m le_rfl a' b' hab hb i' j' hij' hi' hj'
      x' y q V ((htr x' y q V hV).mp ht)
    have e : (m:ℝ) * (M * b) = M * m * b := by ring
    rwa [e] at hbd
  · intro z hz a' b' ha hab hb i j _ hij hi hj x' hx' y hy
    rw [mem_singleton_iff] at hx' hy
    rw [hx', hy]
    obtain ⟨i', j', hij', hi', hj', htr⟩ :=
      trace_transfer hwp hd hpart cw cd hab hb hij hi hj
    have hzext : z ∈ exterior L := marked_ball hL64' hL64 hz
      (by simp only [mem_ofPred_eq, sub_self, abs_zero]; positivity)
    obtain ⟨q, V, hV, hq, ht⟩ := returns_windows d hd hd0 h z (exterior L) hzext v (K₀ * b)
      (mul_nonneg (by linarith) hb0.le) m (fun k hk => by
        obtain ⟨i₀, hi₀⟩ := hmx z hz
        refine ⟨_, marked_ball hL64' hL64 hz, ?_⟩
        have := (hdet ⟨k, hk⟩ n kb hn (hGj _)).2.2 i₀
        rw [hi₀] at this
        exact this) m le_rfl a' b' hab hb i' j' hij' hi' hj'
    refine ⟨q, V, hV, ?_, (htr z z q V hV).mpr ht⟩
    have e : (m:ℝ) * (K₀ * b) = K₀ * m * b := by ring
    rw [e] at hq
    exact hq

end TetrominoDeposition.Ring
