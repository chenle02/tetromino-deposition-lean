/- Le Chen. I2, L:sh-i2. Adapted from Sh/Rays/Tails/Mesh for move reward 3/4. -/
module

public import TetrominoDeposition.Sh.UprightEquilibrium.Rays.Tails.Upper
public import TetrominoDeposition.Mix.ZeroTails.Mesh

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Equilibrium.Rays.Tail

open Graphical Cell

open Mix.ZeroTails (rew dis rew_add dis_add level level_lt first first_exists first_disjoint)
open Mix.ZeroTails (cells grid grid_mono grid_zero grid_last grid_step grid_top grid_step_one
  grid_fine grid_above grid_limit)

section Paths

variable {n : Counts}

/-- Over every window in (0,T] shorter than δ, all paths from the sites up to R move at most one
site and have payment at most one. -/
def Quiet (n : Counts) (T : Time) (R : ℕ) (δ : ℝ) : Prop :=
  ∀ a u : Time, a ≤ u → u ≤ T → (u : ℝ) - a ≤ δ → ∀ z : ℤ, |(z : ℝ)| ≤ R → ∀ x q,
    Hop n a u z x q → |(x : ℝ) - z| ≤ 1 ∧ |q| ≤ 1

theorem quiet_exists (hn : regular n) (T : Time) (R : ℕ) :
    ∃ δ > 0, Quiet n T R δ := by
  let Z : Finset ℤ := Finset.Icc (-(R + 1 : ℤ)) (R + 1)
  let S : Set Time := ⋃ z ∈ Z, {t | t ≤ T ∧ ring n z t}
  have fS : S.Finite := Z.finite_toSet.biUnion fun z _ => (hn z).2.2.2.1 T
  have gap : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ p ∈ fS.toFinset ×ˢ fS.toFinset,
      p.1 ≠ p.2 → δ < |(p.1 : ℝ) - p.2| := by
    refine (eventually_all_finset _).mpr fun p _ => ?_
    by_cases h : p.1 = p.2
    · exact Eventually.of_forall fun _ k => (k h).elim
    · have : 0 < |(p.1 : ℝ) - p.2| :=
        abs_pos.mpr (sub_ne_zero.mpr fun k => h (NNReal.coe_injective k))
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds this)] with δ hδ _ using hδ
  obtain ⟨δ,h₁,hδ⟩ := (gap.and self_mem_nhdsWithin).exists
  refine ⟨δ,hδ,fun a u _ hu hd z hz x q h => ?_⟩
  obtain ⟨l,⟨_,h⟩,rfl⟩ := h
  have hz' : |z| ≤ (R : ℤ) := by exact_mod_cast hz
  rw [abs_le] at hz'
  have inZ : z ∈ Z := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  cases h with
  | stop => simp [reward]
  | @step _ _ v i g c rest _ q' hv fire hit _ hc tail =>
    have hr : ring n z v := (cover_iff (b := full)).mp ⟨i,g,fire,hit⟩
    obtain ⟨_,rfl⟩ := fire
    have hc' : c = -1 ∨ c = 0 ∨ c = 1 := by
      simpa [marks,full,(cell_data true).2.1] using hc
    have hv' : a < v ∧ v ≤ u := hv
    have inZ' : i + c ∈ Z := by
      simp only [marks,(cell_data _).1,Finset.mem_singleton,sub_eq_zero] at hit
      refine Finset.mem_Icc.mpr ?_
      rcases hc' with rfl | rfl | rfl <;> constructor <;> omega
    cases tail with
    | stop =>
      simp only [marks,(cell_data _).1,Finset.mem_singleton,sub_eq_zero] at hit
      subst i
      rcases hc' with rfl | rfl | rfl <;> norm_num [reward]
    | @step _ _ v' i' g' _ _ _ _ hv₂ fire' hit' _ _ _ =>
      have hr' : ring n (i+c) v' := (cover_iff (b := full)).mp ⟨i',g',fire',hit'⟩
      have hv₂' : a < v' ∧ v' < v := hv₂
      have m : v ∈ S := mem_iUnion₂.mpr ⟨z,inZ,hv'.2.trans hu,hr⟩
      have m' : v' ∈ S :=
        mem_iUnion₂.mpr ⟨i + c,inZ',(hv₂'.2.le.trans hv'.2).trans hu,hr'⟩
      have := h₁ (v,v') (by simp [m, m']) hv₂'.2.ne'
      have k₁ : (v' : ℝ) < v := NNReal.coe_lt_coe.mpr hv₂'.2
      have k₂ : (a : ℝ) < v' := NNReal.coe_lt_coe.mpr hv₂'.1
      have k₃ : (v : ℝ) ≤ u := NNReal.coe_le_coe.mpr hv'.2
      dsimp only at this
      rw [abs_of_pos (by linarith)] at this
      linarith

/-- Extend each suffix by staying and use the two unit slopes to bound the cut site. -/
theorem spread_exists (hn : good n) (s : Time) (y : ℤ) : ∃ R : ℕ,
    ∀ a ≤ s, ∀ x q, Hop n a s y x q → |(x : ℝ)| ≤ R := by
  let V := fun b => score (3/4) n full y (initialWindow s) .output b
  obtain ⟨R,hR⟩ := exists_nat_ge (|(y : ℝ)| + max (V 1) (V (-1)))
  refine ⟨R,fun a ha x q h => ?_⟩
  obtain ⟨p,hp⟩ := hop_stay hn 0 a x
  have j := h.join hp bot_le ha
  have up : q+p+1*((x:ℝ)-y) ≤ V 1 := (score_greatest hn s 1 y).2 ⟨x,_,j,rfl⟩
  have lo : q+p+(-1)*((x:ℝ)-y) ≤ V (-1) := (score_greatest hn s (-1) y).2 ⟨x,_,j,rfl⟩
  rw [abs_le]
  constructor <;> linarith [le_max_left (V 1) (V (-1)), le_max_right (V 1) (V (-1)),
    le_abs_self (y : ℝ), neg_abs_le (y : ℝ), j.nonneg]

end Paths

variable {Ω : Type*} {N : Ω → Counts} {g : ℝ → ℝ} {b ν η : ℝ}

/-- On a quiet grid with bounded paths the output is tame. -/
lemma tame_of {ω : Ω} (hω : Fine (N ω)) {s : Time} {R m : ℕ} {δ : ℝ}
    (q : Quiet (N ω) s R δ) (hm : (s : ℝ) / cells s m ≤ δ) {y : ℤ}
    (hR : ∀ a ≤ s, ∀ x q, Hop (N ω) a s y x q → |(x : ℝ)| ≤ R) :
    ω ∈ tame N R (grid s m) (cells s m) y := by
  refine (mem_tame hω (grid_mono s m)).mpr ⟨fun k _ => ?_,fun k _ x q h => ?_⟩
  · have hk := grid_mono s m k.le_succ
    refine (mem_calm hω hk).mpr fun z hz => ?_
    have q := q _ _ hk (min_le_right _ _) ((grid_step s m k).trans hm) z hz
    refine ⟨fun x p h => ⟨(q x p h).1,(le_abs_self _).trans (q x p h).2⟩,?_⟩
    obtain ⟨p,h⟩ := hop_stay hω.1 (grid s m k) (grid s m (k+1)) z
    exact ⟨z,p,h,by linarith [(abs_le.mp (q z p h).2).1]⟩
  · rw [grid_last] at h
    exact hR _ (min_le_right _ _) x q h

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ}

/-- All paths from y stay in [-R,R]. -/
def held (N : Ω → Counts) (s : Time) (y : ℤ) (R : ℕ) : Set Ω :=
  {ω | ∀ a ≤ s, ∀ x q, Hop (N ω) a s y x q → |(x : ℝ)| ≤ R}

omit [MeasurableSpace Ω] in
lemma held_mono (s : Time) (y : ℤ) : Monotone (held N s y) := fun _ _ h _ hω a ha x q hx =>
  (hω a ha x q hx).trans (Nat.cast_le.mpr h)

/-- Some path from the box [m,m+L] has reward plus η/2 |d| above c, at any real cut. -/
def over (g : ℝ → ℝ) (b ν η : ℝ) (N : Ω → Counts) (s : Time) (m L c : ℝ) : Set Ω :=
  {ω | ∃ y : ℤ, (m ≤ y ∧ (y : ℝ) ≤ m + L) ∧ ∃ a ≤ s, ∃ x q, Hop (N ω) a s y x q ∧
    c < rew g b a s y x q + η / 2 * |dis ν a s y x|}

/-- **The upper tail.** -/
theorem upper_tail (F : Facts g P N b ν η B) : ∃ A M T₀ : ℝ, 0 ≤ A ∧ 24 ≤ M ∧ 1 ≤ T₀ ∧
    ∀ T, T₀ ≤ T → ∀ s : Time, (s : ℝ) ≤ T → ∀ m c : ℝ,
      let L := M * scale P N b T
      P (over g b ν η N s m L c) ≤ ENNReal.ofReal (Real.exp (A - c / L)) := by
  obtain ⟨A,M,T₀,hA,hM,hT₀,up⟩ := upper_grid F
  set c₀ := 2 + |b| + |g b| + |ν| with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  refine ⟨A + c₀,M,T₀,by linarith,hM,hT₀,fun T hT s hs m c => ?_⟩
  intro L
  have hD := F.scale_pos (hT₀.trans hT)
  have hL1 : 1 ≤ L := one_le_mul_of_one_le_of_one_le (by linarith) hD
  have hη := F.pos
  let H (R : ℕ) : Set Ω := ⋂ y : ℤ, ⋂ _ : m ≤ y ∧ (y : ℝ) ≤ m + L, held N s y R
  refine grid_limit (H := H)
    (E := fun R k => tall g b ν η N R (grid s k) L (cells s k) m (c - c₀))
    (fun R R' h => iInter₂_mono fun y _ => held_mono s y h) ?_ (fun R k => ?_) (Real.exp_pos _).le
    (fun R k => ?_) fun R => ?_
  · filter_upwards [F.fine] with ω hω _
    have fin : {y : ℤ | m ≤ y ∧ (y : ℝ) ≤ m + L}.Finite :=
      (finite_Icc ⌈m⌉ ⌊m + L⌋).subset fun y hy => ⟨Int.ceil_le.mpr hy.1,Int.le_floor.mpr hy.2⟩
    choose r hr using fun y => spread_exists hω.1 s y
    obtain ⟨R,hR⟩ := (fin.image r).bddAbove
    exact ⟨R,mem_iInter₂.mpr fun y hy => held_mono s y (hR (mem_image_of_mem r hy)) (hr y)⟩
  · exact past_le F.clocks _ _ (tall_past (grid_mono s k) R L (cells s k) m _)
  · refine (up T hT R (grid s k) (grid_mono s k) (grid_step_one s k) (cells s k)
      (by rw [grid_last]; exact hs) m (c - c₀)).trans ?_
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have : c₀ / L ≤ c₀ := div_le_self hc₀0 hL1
    change A - (c - c₀) / L ≤ A + c₀ - c / L
    rw [sub_div]; linarith
  · filter_upwards [F.fine] with ω hω h
    obtain ⟨⟨y,hy,a,ha,x,q,hx,hq⟩,hR⟩ := h
    have hR := mem_iInter₂.mp hR y hy
    obtain ⟨δ,hδ,qu⟩ := quiet_exists hω.1.1 s R
    obtain ⟨K,hK⟩ := grid_fine s hδ
    refine ⟨K,fun k hk => ?_⟩
    have fine := hK k hk
    obtain ⟨i,hi,h₁,h₂⟩ := grid_above ha k
    have his : grid s k i ≤ s := min_le_right _ _
    obtain ⟨z,q₁,q₂,hz,hx₂,rfl⟩ := hx.split h₁ his
    obtain ⟨c₁,c₂⟩ := qu a _ h₁ his (h₂.trans fine) z (hR _ his z q₁ hz) x q₂ hx₂
    have cell := cell_change (g := g) (b := b) (ν := ν) (η := η / 2) (by linarith [F.small]) h₁
      (h₂.trans (grid_top s k)) c₁ ((le_abs_self _).trans c₂)
    refine (mem_tall hω (grid_mono s k)).mpr ⟨y,hy,tame_of hω qu fine hR,i,hi,z,q₁,?_⟩
    rw [grid_last]
    refine ⟨hz,?_⟩
    rw [rew_add g b a (grid s k i) s y z x, dis_add ν a (grid s k i) s y z x] at hq
    have tri := abs_add_le (dis ν (grid s k i) s y z) (dis ν a (grid s k i) z x)
    have t' := mul_le_mul_of_nonneg_left tri (by linarith : 0 ≤ η / 2)
    rw [← hc₀] at cell
    linarith

end TetrominoDeposition.Sh.Upright.Equilibrium.Rays.Tail
