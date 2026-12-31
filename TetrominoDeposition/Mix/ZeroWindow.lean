/-
Le Chen. Two profiles on the same clocks and the same noise at fraction zero. Their difference
moves at rings only, where it goes between its three old values. So the total bond difference
in a window grows by at most the two outside bonds at each ring of an end site. The noise
cancels. Book, Chapter 14, L:power-contraction.
-/
module

public import TetrominoDeposition.Mix.ZeroFlow
public import TetrominoDeposition.Speed.FlowContraction

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.ZeroRays

open Graphical Cell Speed

variable {n : Counts} {w : Noise}

/-- The heights at age t from the profile f. -/
abbrev heightAt (n : Counts) (w : Noise) (f : Profile ℝ) (t : Time) : Profile ℝ :=
  fun x => reader (n,w,f) x t

/-- The heights just before t. -/
def before (n : Counts) (w : Noise) (f : Profile ℝ) (t : Time) : Profile ℝ :=
  fun x => leftLim (reader (n,w,f) x) t

lemma heightAt_zero (h : Regular n w) (f : Profile ℝ) : heightAt n w f 0 = f :=
  funext fun x => (reader_path h f x).1

/-- Without a ring the difference of two heights does not move. -/
lemma diff_still (h : Regular n w) (f g : Profile ℝ) {x : ℤ} {r t : Time} (hrt : r ≤ t)
    (q : ∀ v ∈ Ioc r t, ¬ ring n x v) :
    heightAt n w f t x - heightAt n w g t x = heightAt n w f r x - heightAt n w g r x := by
  have e := quiet_count h.1.1 hrt q
  have h₁ := (reader_path h f x).2.2.1 r t hrt e
  have h₂ := (reader_path h g x).2.2.1 r t hrt e
  simp only [heightAt]
  linarith

lemma before_tendsto (h : Regular n w) (f : Profile ℝ) (x : ℤ) {u : Time} (hu : 0 < u) :
    Tendsto (fun t => heightAt n w f t x) (𝓝[<] u) (𝓝 (before n w f u x)) := by
  have hne := nhdsLT_neBot_of_exists_lt ⟨0, hu⟩
  obtain ⟨y, hy⟩ := (reader_path h f x).2.1.tendsto_nhdsLT u
  rw [before, leftLim_eq_of_tendsto hy]
  exact hy

/-- Without a ring in (r,u) the difference just before u is the difference at r. -/
lemma diff_before (h : Regular n w) (f g : Profile ℝ) {x : ℤ} {r u : Time} (hru : r < u)
    (q : ∀ v ∈ Ioo r u, ¬ ring n x v) :
    before n w f u x - before n w g u x = heightAt n w f r x - heightAt n w g r x := by
  have hne := nhdsLT_neBot_of_exists_lt ⟨r, hru⟩
  have hu : 0 < u := (zero_le : (0 : Time) ≤ r).trans_lt hru
  refine tendsto_nhds_unique ((before_tendsto h f x hu).sub (before_tendsto h g x hu)) ?_
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [Ioo_mem_nhdsLT hru] with t ht
  exact diff_still h f g ht.1.le fun v hv => q v ⟨hv.1, hv.2.trans_lt ht.2⟩

/-- The profile with one site lowered by one. A library launch, whose reward is one, then acts
as a ring at fraction zero. -/
def lowered (a : ℤ) (f : Profile ℝ) : Profile ℝ := update f a (f a - 1)

lemma lowered_diff (a : ℤ) (f g : Profile ℝ) (x : ℤ) :
    lowered a f x - lowered a g x = f x - g x := by
  by_cases hx : x = a
  · subst hx; simp [lowered]
  · simp [lowered, update_of_ne hx]

/-- At a ring the difference of two heights is the difference after one launch. -/
lemma diff_ring (h : Regular n w) (f g : Profile ℝ) {a : ℤ} {u : Time} (hr : ring n a u)
    (x : ℤ) : heightAt n w f u x - heightAt n w g u x =
      siteLaunch 0 (a,true) (lowered a (before n w f u)) x -
        siteLaunch 0 (a,true) (lowered a (before n w g u)) x := by
  by_cases hx : x = a
  · subst hx
    have m : x - 1 ≠ x := by omega
    have p : x + 1 ≠ x := by omega
    have e (k : Profile ℝ) : heightAt n w k u x =
        siteLaunch 0 (x,true) (lowered x (before n w k u)) x := by
      have := (reader_path h k x).2.2.2 u hr.1 hr.2
      simp only [heightAt]
      rw [this]
      simp only [siteLaunch, lowered, update_self, update_of_ne m, update_of_ne p, ite_true,
        sub_add_cancel, add_zero, sub_zero, before]
      rw [max_comm (leftLim (reader (n,w,k) (x-1)) u)]
    rw [e f, e g]
  · have hnr : ¬ ring n x u := fun h' => hx (ring_unique h.1.1 h' hr)
    simp only [siteLaunch, update_of_ne hx]
    rw [lowered_diff]
    have hne := nhdsLT_neBot_of_exists_lt ⟨0, hr.1⟩
    refine (tendsto_nhds_unique ((before_tendsto h f x hr.1).sub (before_tendsto h g x hr.1))
      (tendsto_nhds_of_eventually_eq ?_)).symm
    have hq := quiet_left h.1.1 x u
    filter_upwards [hq, self_mem_nhdsWithin] with r hq hru
    refine (diff_still h f g (le_of_lt hru) fun v hv => ?_).symm
    rcases lt_or_eq_of_le hv.2 with hvu | rfl
    · exact hq v ⟨hv.1, hvu⟩
    · exact hnr

lemma bond_congr {f g f' g' : Profile ℝ} {i : ℤ} (h₀ : f i - g i = f' i - g' i)
    (h₁ : f (i+1) - g (i+1) = f' (i+1) - g' (i+1)) : bondDiff f g i = bondDiff f' g' i := by
  unfold bondDiff
  rw [h₀, h₁]

/-- The window bound along the flow. M bounds the two outside bonds on [s,t]. -/
theorem window_heights (h : Regular n w) (f g : Profile ℝ) (L : ℕ) {s t : Time} (hst : s ≤ t)
    (M : ℝ) (hM : ∀ r ∈ Icc s t,
      bondDiff (heightAt n w f r) (heightAt n w g r) (-(L:ℤ)-1) ≤ M ∧
      bondDiff (heightAt n w f r) (heightAt n w g r) L ≤ M) :
    windowSum L (heightAt n w f t) (heightAt n w g t) ≤
      windowSum L (heightAt n w f s) (heightAt n w g s) +
        M * ((ringTimes h.1.1 (-(L:ℤ)) s t).card + (ringTimes h.1.1 L s t).card) := by
  classical
  let F := heightAt n w f
  let G := heightAt n w g
  let W := Finset.Icc (-(L:ℤ)) L
  let T := W.biUnion fun a => ringTimes h.1.1 a s t
  let c : Time → ℝ := fun u =>
    (if ring n (-(L:ℤ)) u then M else 0) + (if ring n L u then M else 0)
  have hT : ∀ {u}, u ∈ T ↔ ∃ a ∈ W, s < u ∧ u ≤ t ∧ ring n a u := by
    intro u; simp [T, mem_ringTimes]
  have hW : ∀ {i : ℤ}, i ∈ Finset.Ico (-(L:ℤ)) L → i ∈ W ∧ i+1 ∈ W := by
    intro i hi; simp only [Finset.mem_Ico] at hi; simp only [W, Finset.mem_Icc]; omega
  have key := jump_sum (fun r => windowSum L (F r) (G r)) c s T t hst
    (fun u hu => by obtain ⟨_, _, h1, h2, _⟩ := hT.1 hu; exact ⟨h1, h2⟩)
    (fun r r' hsr hrr hrt hn' => by
      unfold windowSum
      refine Finset.sum_congr rfl fun i hi => ?_
      have e : ∀ x ∈ W, F r x - G r x = F r' x - G r' x := fun x hx =>
        (diff_still h f g hrr fun v hv hrv => hn' v (hT.2 ⟨x, hx, lt_of_le_of_lt hsr hv.1,
          hv.2.trans hrt, hrv⟩) hv).symm
      exact bond_congr (e i (hW hi).1) (e (i+1) (hW hi).2))
    (fun u hu r hsr hru hn' => by
      obtain ⟨a, haW, hsu, hut, hra⟩ := hT.1 hu
      have hu0 : 0 < u := hra.1
      set f' := lowered a (before n w f u)
      set g' := lowered a (before n w g u)
      have now : windowSum L (F u) (G u) =
          windowSum L (siteLaunch 0 (a,true) f') (siteLaunch 0 (a,true) g') := by
        unfold windowSum
        exact Finset.sum_congr rfl fun i _ =>
          bond_congr (diff_ring h f g hra i) (diff_ring h f g hra (i+1))
      have old : windowSum L f' g' = windowSum L (F r) (G r) := by
        unfold windowSum
        refine Finset.sum_congr rfl fun i hi => ?_
        have e : ∀ x ∈ W, f' x - g' x = F r x - G r x := fun x hx =>
          (lowered_diff a _ _ x).trans (diff_before h f g hru fun v hv hrv =>
            hn' v (hT.2 ⟨x, hx, lt_of_le_of_lt hsr hv.1, (hv.2.trans_le hut).le, hrv⟩) hv)
        exact bond_congr (e i (hW hi).1) (e (i+1) (hW hi).2)
      have hbd : ∀ i : ℤ, (∀ r' ∈ Icc s t, bondDiff (F r') (G r') i ≤ M) →
          bondDiff f' g' i ≤ M := by
        intro i hi
        have hne := nhdsLT_neBot_of_exists_lt ⟨r, hru⟩
        rw [bond_congr (lowered_diff a _ _ i) (lowered_diff a _ _ (i+1))]
        have ht : Tendsto (fun t => bondDiff (F t) (G t) i) (𝓝[<] u)
            (𝓝 (bondDiff (before n w f u) (before n w g u) i)) := by
          unfold bondDiff
          exact (((before_tendsto h f (i+1) hu0).sub (before_tendsto h g (i+1) hu0)).sub
            ((before_tendsto h f i hu0).sub (before_tendsto h g i hu0))).abs
        refine le_of_tendsto ht ?_
        filter_upwards [Ioo_mem_nhdsLT hru] with t' ht'
        exact hi t' ⟨hsr.trans ht'.1.le, (ht'.2.trans_le hut).le⟩
      change windowSum L (F u) (G u) ≤ windowSum L (F r) (G r) + c u
      rw [now, ← old]
      refine (window_launch f' g' (a,true) L).trans ?_
      simp only [c, add_assoc]
      refine add_le_add le_rfl (add_le_add ?_ ?_)
      · split_ifs with h1 h2 h2
        · exact hbd _ fun r' hr' => (hM r' hr').1
        · exact absurd (h1 ▸ hra) h2
        · exact absurd (ring_unique h.1.1 hra h2) h1
        · exact le_rfl
      · split_ifs with h1 h2 h2
        · exact hbd _ fun r' hr' => (hM r' hr').2
        · exact absurd (h1 ▸ hra) h2
        · exact absurd (ring_unique h.1.1 hra h2) h1
        · exact le_rfl)
  refine key.trans (le_of_eq ?_)
  congr 1
  have hcount : ∀ a ∈ W, ∑ u ∈ T, (if ring n a u then M else 0) =
      M * (ringTimes h.1.1 a s t).card := by
    intro a ha
    have hf : T.filter (fun u => ring n a u) = ringTimes h.1.1 a s t := by
      ext u
      simp only [Finset.mem_filter, hT, mem_ringTimes]
      constructor
      · rintro ⟨⟨_, _, h1, h2, _⟩, h3⟩; exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨a, ha, h1, h2, h3⟩, h3⟩
    rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, mul_comm]
  simp only [c, Finset.sum_add_distrib]
  rw [hcount _ (by simp [W]), hcount _ (by simp [W])]
  ring

/-! ### Growth of the difference -/

/-- A path is a search of its length, and it moves by at most one site at each step. -/
lemma route_search {r : ℝ} {a : Time} {e : Bool} {t : Time} {x y : ℤ} {l : List ℤ} {q : ℝ}
    (h : NoiseRoute r n w a e t x l y q) :
    series n a {0} {-1,0,1} l.length x (window e a t) ∧ |y - x| ≤ l.length := by
  induction h with
  | stop => simp [series]
  | @step e t x u c rest y q hu hit last hc tail ih =>
    refine ⟨⟨u, hu, 0, by simp, by simpa using hit, c, ?_, ?_⟩, ?_⟩
    · rcases hc with rfl | rfl | rfl <;> simp
    · simpa [window] using ih.1
    · have h₁ : |c| ≤ 1 := by rcases hc with rfl | rfl | rfl <;> simp
      have h₂ := ih.2
      rw [abs_le] at h₁ h₂ ⊢
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

lemma reader_top (h : Regular n w) (f : Profile ℝ) (t : Time) (y : ℤ) :
    IsGreatest ((fun p : List ℤ × ℤ × ℝ => f p.2.1 + p.2.2) '' noiseRoutes 0 n w 0 t y)
      (reader (n,w,f) y t) := by
  have g := evolve_greatest h f t y
  rwa [evolve_reader h, Real.toNNReal_coe] at g

lemma diff_upper (h : Regular n w) (hd : exactDepth n) (f g : Profile ℝ) {r t : Time}
    (hrt : r ≤ t) (y : ℤ) : heightAt n w f r y - heightAt n w g r y ≤ f y - g y +
      2 * gradMass f y (depthAt n t y) + 2 * gradMass g y (depthAt n t y) := by
  obtain ⟨⟨p, hp, e⟩, -⟩ := reader_top h f r y
  have up := (reader_top h g r y).2 ⟨p, hp, rfl⟩
  obtain ⟨hs, hz⟩ := route_search hp
  have hlen : p.1.length ≤ depthAt n t y :=
    (hd .output {0} {-1,0,1} 0 t (zero_le : (0 : Time) ≤ t) y p.1.length).mp
      (series_mono hs (Ioc_subset_Ioc_right hrt))
  have hD : |p.2.1 - y| ≤ (depthAt n t y : ℤ) := hz.trans (by exact_mod_cast hlen)
  have a := (abs_le.1 (near_diff f hD)).2
  have b := (abs_le.1 (near_diff g hD)).1
  simp only at e up
  simp only [heightAt]
  rw [← e]
  linarith

/-- The bound of one outside bond, with the constants of the library. -/
lemma bond_heights (h : Regular n w) (hd : exactDepth n) (p : Pair) {r t : Time} (hrt : r ≤ t)
    (i : ℤ) : bondDiff (heightAt n w p.1 r) (heightAt n w p.2 r) i ≤ bondBound n t p i := by
  have a₁ := diff_upper h hd p.1 p.2 hrt (i+1)
  have a₂ := diff_upper h hd p.2 p.1 hrt (i+1)
  have b₁ := diff_upper h hd p.1 p.2 hrt i
  have b₂ := diff_upper h hd p.2 p.1 hrt i
  have c₁ := (depthAt n t (i+1)).cast_nonneg (α := ℝ)
  have c₂ := (depthAt n t i).cast_nonneg (α := ℝ)
  have d₁ := le_abs_self ((p.1 (i+1) - p.2 (i+1)) - (p.1 i - p.2 i))
  have d₂ := neg_abs_le ((p.1 (i+1) - p.2 (i+1)) - (p.1 i - p.2 i))
  unfold bondBound bondDiff
  rw [abs_le]
  constructor <;> linarith

/-- The pathwise window bound in cost form. -/
lemma window_cost_zero {S : Type*} [MeasurableSpace S] {N : S → Counts} {W : S → Noise}
    {z : Pair × S}
    (h : Regular (N z.2) (W z.2)) (hd : exactDepth (N z.2)) (L : ℕ) {s t : Time} (hst : s ≤ t) :
    ENNReal.ofReal (windowSum L (heightAt (N z.2) (W z.2) z.1.1 t)
        (heightAt (N z.2) (W z.2) z.1.2 t)) ≤
      ENNReal.ofReal (windowSum L (heightAt (N z.2) (W z.2) z.1.1 s)
        (heightAt (N z.2) (W z.2) z.1.2 s)) + costE N s t L z := by
  set n := N z.2
  set M := bondBound n t z.1 (-(L:ℤ)-1) + bondBound n t z.1 L
  have h1 := bondBound_nonneg n t z.1 (-(L:ℤ)-1)
  have h2 := bondBound_nonneg n t z.1 L
  have hw := window_heights h z.1.1 z.1.2 L hst M fun r hr =>
    ⟨(bond_heights h hd z.1 hr.2 _).trans (le_add_of_nonneg_right h2),
      (bond_heights h hd z.1 hr.2 _).trans (le_add_of_nonneg_left h1)⟩
  have c1 := ring_count h.1.1 (-(L:ℤ)) hst
  have c2 := ring_count h.1.1 (L:ℤ) hst
  have hW0 : 0 ≤ windowSum L (heightAt n (W z.2) z.1.1 s) (heightAt n (W z.2) z.1.2 s) :=
    Finset.sum_nonneg fun _ _ => bondDiff_nonneg _ _ _
  refine (ENNReal.ofReal_le_ofReal hw).trans ?_
  rw [ENNReal.ofReal_add hW0 (by positivity)]
  gcongr
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add h1 h2, mul_comm]
  unfold costE
  gcongr
  · rw [← Nat.cast_add, ENNReal.ofReal_natCast, ← Nat.cast_add]
    exact_mod_cast Nat.add_le_add c1 c2
  · exact ofReal_bondBound N t z _
  · exact ofReal_bondBound N t z _

end TetrominoDeposition.Mix.ZeroRays
