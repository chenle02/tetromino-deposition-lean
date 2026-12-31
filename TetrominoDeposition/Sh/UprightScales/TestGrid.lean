/-
Le Chen. I4a, following SQ1 Q4b. Passage limits and one-step bounds, Chapter 20. Adapted
for the anchor field from this project's Ages modules, SuffixRoute, SuffixPersistence,
SuffixExcess, GridStepRings, GridStepBound, GridStepOvershoot, GridGuard and GridGuardBound.
Adapted from Sh/Scales/TestGrid.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.TestSlab
public import TetrominoDeposition.Ages.GridStepBound
public import TetrominoDeposition.Ages.SuffixRoute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Path

open Graphical Cell

universe v

namespace Diagram

open Ages.Diagram (GridStep suffixGrid gridStep_mesh suffixGrid_iff suffixGrid_bounds)

section

variable {n : Counts} {s t : Time} {x y : ℤ} {k : ℝ}

lemma suffix_passage_le (hn : good n) {a : Time} (hsa : s ≤ a) (hat : a ≤ t) :
    best (3/4) n full a t x y ≤ best (3/4) n full s t x y := by
  refine le_trans ?_ (Sh.join_le (z := x) hn hsa hat)
  exact le_add_of_nonneg_left (best_self (by constructor <;> norm_num) hn hsa)

lemma suffix_passage (hn : good n) (hst : s ≤ t) (hk : best (3/4) n full s t x y = ↑k) :
    ∃ d > s, ∀ a ∈ Ico s d, a ≤ t → best (3/4) n full a t x y = ↑k := by
  obtain ⟨cs,⟨q,h⟩,eq⟩ := ((best_coe hn hst).mp hk).1
  obtain ⟨d,hd,hs⟩ := Ages.suffix_route h (fun _ hv => hv.1)
  refine ⟨d,hd,?_⟩
  intro a ha hat
  refine le_antisymm ((suffix_passage_le hn ha.1 hat).trans hk.le)
    (le_best hn hat ⟨cs,⟨q,?_⟩,eq⟩)
  have he : Ioc s t ∩ Ioi a = Ioc a t := by
    ext v
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨ha.1.trans_lt h.1,h.2⟩,h.1⟩⟩
  simpa only [he] using hs a ha

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {p e u q : ℝ} {x y : ℤ}

lemma continuous_physical (X : Diagram Ω) : Continuous X.physical :=
  continuous_real_toNNReal

lemma suffix_weight (X : Diagram Ω) (hp : 0 ≤ p) (hpe : p ≤ e) (x y : ℤ) (ω : Ω) :
    X.slabWeight (e-p) p x y ω =
      best (3/4) (X.N ω) full (X.physical (e-p)) (X.physical e) x y := by
  rw [slabWeight,slab_start,X.slab_finish (sub_nonneg.mpr hpe) hp,sub_add_cancel]

/-- Close to p from below, the integer reward and both sites are unchanged.
The anchor reward has zero drift. -/
lemma HasScore.persist (h : X.HasScore (e-p) p u x y ω q)
    (hn : good (X.N ω)) (hp : 0 < p) (hpe : p ≤ e) :
    ∃ c ∈ Ico 0 p, ∀ t ∈ Ioc c p, X.HasScore (e-t) t u x y ω (q + (0:ℝ)*(p-t)) := by
  obtain ⟨k,hk,rfl⟩ := h
  change X.slabWeight (e-p) p x y ω = ↑k at hk
  rw [suffix_weight X hp.le hpe] at hk
  obtain ⟨d,hd,hs⟩ := suffix_passage hn (X.physical_mono (sub_le_self _ hp.le)) hk
  have hc : Continuous (fun t : ℝ => X.physical (e-t)) :=
    X.continuous_physical.comp (continuous_const.sub continuous_id)
  have hm : {t : ℝ | X.physical (e-t) < d} ∈ 𝓝 p :=
    (hc.tendsto p) (Iio_mem_nhds hd)
  obtain ⟨c,hc',hsub⟩ := exists_Ioc_subset_of_mem_nhds' hm hp
  refine ⟨c,hc',?_⟩
  intro t ht
  have ht₀ := hc'.1.trans ht.1.le
  refine ⟨k,?_,by ring⟩
  rw [suffix_weight X ht₀ (ht.2.trans hpe)]
  exact hs _ ⟨X.physical_mono (sub_le_sub le_rfl ht.2),hsub ht⟩
    (X.physical_mono (sub_le_self _ ht₀))

/-- A strict test against any continuous threshold admits a rational
duration with the same starting and ending sites. Zero is tested directly. -/
lemma HasScore.rational (h : X.HasScore (e-p) p u x y ω q)
    (hn : good (X.N ω)) (hp : 0 ≤ p) (hpe : p ≤ e)
    {g : ℝ → ℝ} (hg : Continuous g) (hs : g p < q) :
    ∃ t : ℚ, (t : ℝ) ∈ Icc 0 p ∧ ∃ b, X.HasScore (e-t) t u x y ω b ∧ g t < b := by
  rcases hp.eq_or_lt with hzero | hpos
  · subst p
    exact ⟨0,by simp,q,by simpa only [Rat.cast_zero] using h,by simpa only [Rat.cast_zero] using hs⟩
  obtain ⟨c,hc,hkeep⟩ := h.persist hn hpos hpe
  have hc' : Continuous (fun t : ℝ => q + (0:ℝ)*(p-t)) :=
    continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id))
  have hm : {t : ℝ | g t < q + (0:ℝ)*(p-t)} ∈ 𝓝 p :=
    (isOpen_lt hg hc').mem_nhds (by simpa using hs)
  obtain ⟨d,hd,htest⟩ := exists_Ioc_subset_of_mem_nhds' hm hc.2
  obtain ⟨t,ht₁,ht₂⟩ := exists_rat_btwn hd.2
  have ht : (t : ℝ) ∈ Ioc c p := ⟨hd.1.trans_lt ht₁,ht₂.le⟩
  exact ⟨t,⟨hc.1.trans ht.1.le,ht.2⟩,_,hkeep t ht,htest ⟨ht₁,ht₂.le⟩⟩

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {r e : ℝ}

lemma suffix_threshold_grid (hn : good (X.N ω)) (hr : 0 ≤ r) (hre : r ≤ e)
    (F : Finset ℤ) (u : ℝ) (g : ℤ → ℤ → ℝ → ℝ) (hg : ∀ x y, Continuous (g x y)) :
    (∃ p ∈ Icc 0 r, ∃ y ∈ F, ∃ x q, X.HasScore (e-p) p u x y ω q ∧ g x y p < q) ↔
    ∃ n, ∃ p ∈ suffixGrid r n, ∃ y ∈ F, ∃ x q,
      X.HasScore (e-p) p u x y ω q ∧ g x y p < q := by
  apply suffixGrid_iff hr
  rintro p hp ⟨y,hy,x,q,hq,hs⟩
  obtain ⟨t,ht,b,hb,hgt⟩ := hq.rational hn hp.1 (hp.2.trans hre) (hg x y) hs
  exact ⟨t,ht,y,hy,x,b,hb,hgt⟩

/-- The drift v and the penalty coefficient l are arbitrary. -/
lemma suffix_excess_grid (hn : good (X.N ω)) (hr : 0 ≤ r) (hre : r ≤ e)
    (F : Finset ℤ) (u v l ξ z : ℝ) :
    (∃ p ∈ Icc 0 r, ∃ y ∈ F, ∃ x q, X.HasScore (e-p) p u x y ω q ∧
      z < q - p*v + l*|(x : ℝ)-y-ξ*p|) ↔
    ∃ n, ∃ p ∈ suffixGrid r n, ∃ y ∈ F, ∃ x q, X.HasScore (e-p) p u x y ω q ∧
      z < q - p*v + l*|(x : ℝ)-y-ξ*p| := by
  let g := fun x y : ℤ => fun p : ℝ => z + p*v - l*|(x : ℝ)-y-ξ*p|
  have hg (x y : ℤ) : Continuous (g x y) := by unfold g; fun_prop
  have he (x y : ℤ) (p q : ℝ) : g x y p < q ↔ z < q - p*v + l*|(x : ℝ)-y-ξ*p| := by
    unfold g
    constructor <;> intro h <;> linarith only [h]
  simpa only [he] using suffix_threshold_grid hn hr hre F u g hg

lemma mem_excess_iff_grid (hn : good (X.N ω)) (hr : 0 ≤ r) (hre : r ≤ e)
    (u l H ξ z : ℝ) (i j : ℤ) :
    ω ∈ X.excess u r l H ξ e z i j ↔
    ∃ n, ∃ p ∈ suffixGrid r n, ∃ y ∈ Icc i j, ∃ x q, X.HasScore (e-p) p u x y ω q ∧
      z * H < q - p * X.speed u + (l/2) * |(x : ℝ) - y - ξ*p| := by
  simpa only [excess,mem_ofPred_eq,Finset.mem_Icc,mem_Icc] using
    suffix_excess_grid hn hr hre (Finset.Icc i j) u (X.speed u) (l/2) ξ (z*H)

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {r e p q ε : ℝ} {n : ℕ}

lemma grid_finish_le (h : GridStep (suffixGrid r n) p q)
    (X : Diagram Ω) (hr : 0 ≤ r) (hre : r ≤ e) :
    (X.slab (e-q) (q-p)).val.2 ≤ X.physical e := by
  have hq := (suffixGrid_bounds hr h.right).2.trans hre
  rw [X.slab_finish (sub_nonneg.mpr hq) (sub_nonneg.mpr h.le),
    show e-q+(q-p) = e-p by ring]
  exact X.physical_mono (sub_le_self e (suffixGrid_bounds hr h.left).1)

lemma gridStep_duration (X : Diagram Ω) (hr : 0 ≤ r) (hε : 0 < ε) (e : ℝ) :
    ∀ᶠ n in atTop, ∀ p q, GridStep (suffixGrid r n) p q →
      let w := X.slab (e-q) (q-p)
      (w.val.2 : ℝ) - w.val.1 < ε := by
  filter_upwards [gridStep_mesh hr hε] with n h p q hpq
  dsimp only
  rw [slab_start]
  change ((X.physical (e-q) + X.physical (q-p) : Time) : ℝ) - X.physical (e-q) < ε
  rw [NNReal.coe_add,add_sub_cancel_left,physical,Real.coe_toNNReal _
    (sub_nonneg.mpr hpq.le)]
  exact h p q hpq

/-- Check each pair of successive sites. The second ring must be strictly
earlier than the first, including when the first lies on the right endpoint. -/
lemma gridStep_rings (hn : regular (X.N ω)) (hr : 0 ≤ r) (hre : r ≤ e) (F : Finset ℤ) :
    ∀ᶠ n in atTop, ∀ y ∈ F, ∀ z ∈ Finset.Icc (y-1) (y+1),
      ∀ p q, GridStep (suffixGrid r n) p q →
      let w := X.slab (e-q) (q-p)
      ∀ u ∈ Ioc w.val.1 w.val.2, ring (X.N ω) y u →
        ∀ v ∈ Ioo w.val.1 u, ¬ring (X.N ω) z v := by
  let S (i : ℤ) := {t | t ≤ X.physical e ∧ ring (X.N ω) i t}
  have hf (i : ℤ) : (S i).Finite := (hn i).2.2.2.1 _
  refine (eventually_all_finset F).mpr fun y _ => (eventually_all_finset _).mpr fun z _ => ?_
  have hs : ∀ᶠ n in atTop, ∀ u ∈ S y, ∀ v ∈ S z, v < u →
      ∀ p q, GridStep (suffixGrid r n) p q →
      let w := X.slab (e-q) (q-p)
      (w.val.2 : ℝ) - w.val.1 < (u : ℝ) - v := by
    refine (hf y).eventually_all.mpr fun u _ => (hf z).eventually_all.mpr fun v _ => ?_
    by_cases hv : v < u
    · exact (gridStep_duration X hr (sub_pos.mpr (NNReal.coe_lt_coe.mpr hv)) e).mono
        fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hv h).elim
  filter_upwards [hs] with n h p q hpq
  dsimp only
  intro u hu hy v hv hz
  have ht := hu.2.trans (grid_finish_le hpq X hr hre)
  have hlt := h u ⟨ht,hy⟩ v ⟨hv.2.le.trans ht,hz⟩ hv.2 p q hpq
  exact hlt.not_ge (sub_le_sub (NNReal.coe_le_coe.mpr hu.2) (NNReal.coe_le_coe.mpr hv.1.le))

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω} {r e : ℝ}

/-- One grid refinement works simultaneously for all sites, steps and
reachable starting columns. In backward duration the step runs from p to q. -/
lemma gridStep_weight (hn : good (X.N ω)) (hr : 0 ≤ r) (hre : r ≤ e) (F : Finset ℤ) :
    ∀ᶠ n in atTop, ∀ p q, GridStep (suffixGrid r n) p q →
      ∀ y ∈ F, ∀ (x : ℤ) (k : ℝ), X.slabWeight (e-q) (q-p) x y ω = ↑k →
        |x-y| ≤ 1 ∧ 0 ≤ k ∧ k ≤ 1 := by
  filter_upwards [gridStep_rings hn.1 hr hre F] with n h p q hpq y hy x k hk
  obtain ⟨cs,⟨_,hcs⟩,eq⟩ := ((best_coe hn (X.slab (e-q) (q-p)).property).mp hk).1
  have hs := Ages.Diagram.gridStep_route hcs (fun z hz => h y hy z hz p q hpq)
  obtain ⟨hd,_,_⟩ := cell_size hcs
  have hl : (cs.length : ℤ) ≤ 1 := by exact_mod_cast hs
  rw [eq]
  have bounds := reward_bounds (ρ := 3/4) (by constructor <;> norm_num) cs
  exact ⟨hd.trans hl,(mul_nonneg (by norm_num : (0:ℝ) ≤ 3/4) (Nat.cast_nonneg _)).trans bounds.1,
    bounds.2.trans (by exact_mod_cast hs)⟩

lemma gridStep_hasScore (hn : good (X.N ω)) (hr : 0 ≤ r) (hre : r ≤ e) (F : Finset ℤ) :
    ∀ᶠ n in atTop, ∀ p q, GridStep (suffixGrid r n) p q →
      ∀ y ∈ F, ∀ x w b, X.HasScore (e-q) (q-p) w x y ω b →
        |x-y| ≤ 1 ∧ ∃ k : ℝ, 0 ≤ k ∧ k ≤ 1 ∧ X.slabWeight (e-q) (q-p) x y ω = ↑k ∧
          b = k + w * ((x : ℝ) - y) := by
  filter_upwards [gridStep_weight hn hr hre F] with n h p q hpq y hy x w b hb
  obtain ⟨k,hk,he⟩ := hb
  obtain ⟨hd,h₀,h₁⟩ := h p q hpq y hy x k hk
  exact ⟨hd,k,h₀,h₁,hk,he⟩

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω} {r e ε : ℝ}

/-- The centring rate v is fixed before refining the grid. The estimate
then holds for every slope and every reachable starting point. -/
lemma gridStep_centred (hn : good (X.N ω)) (hr : 0 ≤ r) (hre : r ≤ e)
    (F : Finset ℤ) (v : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p q, GridStep (suffixGrid r n) p q →
      ∀ y ∈ F, ∀ x w b, X.HasScore (e-q) (q-p) w x y ω b →
        |x-y| ≤ 1 ∧ |b - (q-p)*v| ≤ 1 + |w| + ε := by
  have hv := add_pos_of_nonneg_of_pos (abs_nonneg (v)) zero_lt_one
  filter_upwards [gridStep_hasScore hn hr hre F,gridStep_mesh hr (div_pos hε hv)]
    with n h hm p q hpq y hy x w b hb
  obtain ⟨hd,k,h₀,h₁,_,he⟩ := h p q hpq y hy x w b hb
  have hqp := sub_nonneg.mpr hpq.le
  have hcent : |(q-p)*(v)| ≤ ε := by
    rw [abs_mul,abs_of_nonneg hqp]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hqp).trans
      ((lt_div_iff₀ hv).mp (hm p q hpq)).le
  have hdx : |(x : ℝ)-y| ≤ 1 := by exact_mod_cast hd
  have htilt : |w * ((x : ℝ)-y)| ≤ |w| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg w) hdx
  have hheight : |k| ≤ 1 := by rwa [abs_of_nonneg h₀]
  refine ⟨hd,?_⟩
  rw [show b - (q-p)*v = (k + w*((x : ℝ)-y)) - (q-p)*(v) by rw [he]]
  exact (abs_sub _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add hheight htilt)) hcent)

lemma gridStep_overshoot (hn : good (X.N ω)) (hr : 0 ≤ r) (hre : r ≤ e)
    (F : Finset ℤ) (v : ℝ) :
    ∀ᶠ n in atTop, ∀ p q, GridStep (suffixGrid r n) p q →
      ∀ y ∈ F, ∀ x w b, |w| ≤ 2 → X.HasScore (e-q) (q-p) w x y ω b →
        |x-y| ≤ 1 ∧ |b - (q-p)*v| ≤ 4 := by
  filter_upwards [gridStep_centred hn hr hre F v zero_lt_one] with n h p q hpq y hy x w b hw hb
  obtain ⟨hd,hs⟩ := h p q hpq y hy x w b hb
  exact ⟨hd,by linarith only [hs,hw]⟩

end

section

variable {Ω : Type*} [MeasurableSpace Ω]

def Guard (X : Diagram Ω) (e w V B : ℝ) (G : Finset ℝ) (y : ℤ) (ω : Ω) : Prop :=
  ∀ s t : ℝ, GridStep G s t → ∀ (z : ℤ) (b : ℝ), X.HasScore (e-s) s w z y ω b →
    ∀ (x : ℤ) (c : ℝ), X.HasScore (e-t) (t-s) w x z ω c → c - (t-s)*V ≤ B

variable {X : Diagram Ω} {ω : Ω} {e p s w V B b c : ℝ} {x y z : ℤ}
  {G G' : Finset ℝ}

lemma HasScore.join_suffix (h : X.HasScore (e-p) p w z y ω b)
    (h' : X.HasScore (e-p-s) s w x z ω c) (hn : good (X.N ω))
    (hp : 0 ≤ p) (hs : s ∈ Icc 0 (e-p)) :
    ∃ a, X.HasScore (e-(p+s)) (p+s) w x y ω a ∧ c+b ≤ a := by
  have hlate : X.HasScore (e-p-s+s) p w z y ω b := by rwa [sub_add_cancel]
  simpa only [show e-p-s = e-(p+s) by ring,add_comm s p] using
    h'.join hlate hn (sub_nonneg.mpr hs.2) hs.1 hp

/-- A bound on the original grid controls every step after restarting
at a reachable site, with the new durations measured from the cut. -/
lemma Guard.inherit (hg : X.Guard e w V B G y ω) (hn : good (X.N ω))
    (hp : p ∈ Icc 0 e) (hb : X.HasScore (e-p) p w z y ω b)
    (hsub : ∀ s ∈ G', s ∈ Icc 0 (e-p))
    (hmove : ∀ s t, GridStep G' s t → GridStep G (p+s) (p+t)) :
    X.Guard (e-p) w V B G' z ω := by
  intro s t hst i a ha x c hc
  obtain ⟨d,hd,_⟩ := hb.join_suffix ha hn hp.1 (hsub s hst.left)
  have h := hg (p+s) (p+t) (hmove s t hst) i d hd x c
  rw [show e-(p+t) = e-p-t by ring,show p+t-(p+s) = t-s by ring] at h
  exact h hc

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {e r p w V B b : ℝ} {x y : ℤ}

/-- Staying at the starting site on the prefix gives a full reachable pair. -/
lemma HasScore.full_reach (h : X.HasScore (e-p) p w x y ω b)
    (hn : good (X.N ω)) (hp : p ∈ Icc 0 r) (hre : r ≤ e) :
    X.slabWeight (e-r) r x y ω ≠ ⊥ := by
  obtain ⟨k,hk,_⟩ := h
  change X.slabWeight (e-p) p x y ω = ↑k at hk
  rw [suffix_weight X hp.1 (hp.2.trans hre)] at hk
  rw [suffix_weight X (hp.1.trans hp.2) hre]
  exact ne_bot_of_gt (((WithBot.bot_lt_coe k).trans_le hk.ge).trans_le
    (suffix_passage_le hn (X.physical_mono (sub_le_sub le_rfl hp.2))
      (X.physical_mono (sub_le_self _ hp.1))))

lemma finite_suffix_starts (hn : good (X.N ω)) (hre : r ≤ e) (F : Finset ℤ) :
    ∃ D : Finset ℤ, ∀ y ∈ F, ∀ p ∈ Icc 0 r, ∀ x w b,
      X.HasScore (e-p) p w x y ω b → x ∈ D := by
  let S := fun y : ℤ => {x | X.slabWeight (e-r) r x y ω ≠ ⊥}
  have hf (y : ℤ) : (S y).Finite := by
    let W := X.slab (e-r) r
    apply (((path_formula hn (marks full) W.val.1 W.val.2 W.property y).1).image
      fun p => p.2.1).subset
    intro x hx
    obtain ⟨k,_,cs,⟨q,hq⟩,_⟩ := optimal hn W.property (show X.slabWeight (e-r) r x y ω ≠ ⊥ from hx)
    exact ⟨(cs,x,q),hq,rfl⟩
  have hD := F.finite_toSet.biUnion fun y _ => hf y
  refine ⟨hD.toFinset,?_⟩
  intro y hy p hp x w b hb
  exact hD.mem_toFinset.mpr (mem_iUnion₂.mpr ⟨y,hy,hb.full_reach hn hp hre⟩)

/-- The refinement may depend on the realization and on the fixed rate V.
All slopes in the bounded band and all terminal sites are covered at once. -/
lemma guard_band_eventually (hn : good (X.N ω)) (hr : 0 ≤ r) (hre : r ≤ e)
    (F : Finset ℤ) (V : ℝ) :
    ∀ᶠ n in atTop, ∀ y ∈ F, ∀ w B : ℝ, |w| ≤ 2 → 4 ≤ B →
      X.Guard e w V B (suffixGrid r n) y ω := by
  obtain ⟨D,hD⟩ := finite_suffix_starts hn hre F
  filter_upwards [gridStep_overshoot hn hr hre D V] with n h y hy w B hw hB
  intro s t hst z b hb x c hc
  have hz := hD y hy s (suffixGrid_bounds hr hst.left) z w b hb
  exact (le_abs_self _).trans ((h s t hst z hz x w c hw hc).2.trans hB)

lemma guard_eventually (hn : good (X.N ω)) (hr : 0 ≤ r) (hre : r ≤ e)
    (F : Finset ℤ) (V : ℝ) (hw : |w| ≤ 2) (hB : 4 ≤ B) :
    ∀ᶠ n in atTop, ∀ y ∈ F, X.Guard e w V B (suffixGrid r n) y ω :=
  (guard_band_eventually hn hr hre F V).mono fun _ h y hy => h y hy w B hw hB

end

end Diagram

end TetrominoDeposition.Sh.UprightScales.Path
