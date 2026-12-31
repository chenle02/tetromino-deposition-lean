/-
Le Chen. I5. Book, Chapter 20. Adapted from SQ1 Q7, Sh/Contacts/ ExclusionHull, FastBand,
FastCarry, WinSet.
-/
module

public import TetrominoDeposition.Sh.UprightContacts.LocalTests
public import TetrominoDeposition.Cell.SlabWinSet
public import TetrominoDeposition.Sh.UprightContacts.Core.Affected
public import TetrominoDeposition.Shells.LineInput.Peel
public import TetrominoDeposition.Sh.Anchor.Closure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

open ProbabilityTheory
open BarTest (returns fast twoFast)
open Cell (Bits ClockField fieldOf clocksOf SitePaths)
open Cell.Competition (countsOf)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {s ℓ : Time} {i : ℤ} {w : ℕ} {b v : ℝ}

lemma full_ae {M : Ω → Bits} (hc : MarkedClocks 1 P N M) :
    ∀ᵐ x ∂P, M x = full := by
  have hall : ∀ᵐ x ∂P, ∀ j, M x j = true := by
    apply ae_all_iff.mpr
    intro j
    have hm := hc.2.2.2.2 j
    rw [bernoulliMeasure_one] at hm
    exact hasLaw_dirac_iff.mp hm
  exact hall.mono fun x hx => funext hx

/-- A field with the prescribed return test and no actual return can
be discarded on a measurable null set, even under a later redraw. -/
lemma return_hull (hc : MarkedClocks 1 P N (fun _ => full))
    {F : Set ClockField} (mF : MeasurableSet F)
    (hF : ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (N' : Ω' → Counts), Clocks P' N' →
      ∀ᵐ x ∂P', fieldOf (N' x) full ∈ F → returns (N' x) s ℓ i w ((v+b) * ℓ)) :
    ∃ T : Set ClockField, MeasurableSet T ∧ P {x | fieldOf (N x) full ∈ T} ≤ 0 ∧
      ∀ x, SitePaths x → x ∈ F → x ∉ T → returns (countsOf x) s ℓ i w ((v+b) * ℓ) := by
  obtain ⟨T,mT,hT,hb⟩ := Cell.Slab.hull_on.{u} hc mF (e := 0)
    (Q := fun n _ => ¬ returns n s ℓ i w ((v+b) * ℓ)) (by
      intro Ω' _ P' _ N' B' hc'
      refine le_of_eq (measure_eq_zero_iff_ae_notMem.mpr ?_)
      filter_upwards [full_ae hc',hF Ω' P' N' hc'.1] with x h₁ h₂ hx
      exact hx.2 (h₂ (h₁ ▸ hx.1)))
  exact ⟨T,mT,hT,fun x hx hf h => Classical.byContradiction fun hn => h (hb x hx hf hn)⟩

/-- In the exterior argument the redraw may be checked on arbitrary
site paths. Include bad counts in the hull to recover regularity there. -/
lemma fast_hull (hc : MarkedClocks 1 P N (fun _ => full))
    {e : ℝ≥0∞}
    (hF : ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (N' : Ω' → Counts), Clocks P' N' →
      P' {x | twoFast (N' x) v s ℓ i w (0.995 * b * ℓ)} ≤ e ∧
      P' {x | ∃ p, fast (N' x) v s ℓ i w (3 * b * ℓ) p} ≤ e) :
    ∃ T : Set ClockField, MeasurableSet T ∧ P {x | fieldOf (N x) full ∈ T} ≤ e + e ∧
      ∀ x, SitePaths x → x ∉ T → regular (countsOf x) ∧
        ¬ twoFast (countsOf x) v s ℓ i w (0.995 * b * ℓ) ∧
        ¬ ∃ p, fast (countsOf x) v s ℓ i w (3 * b * ℓ) p := by
  obtain ⟨T,mT,hT,hb⟩ := Cell.field_hull.{u} hc (e := e + e)
    (Bad := fun n _ => ¬ regular n ∨ twoFast n v s ℓ i w (0.995 * b * ℓ) ∨
      ∃ p, fast n v s ℓ i w (3 * b * ℓ) p) (by
      intro Ω' _ P' _ N' B' hc'
      obtain ⟨h₁,h₂⟩ := hF Ω' P' N' hc'.1
      refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans (add_le_add h₁ h₂))
      filter_upwards [regular_ae hc'.1] with x hx he
      exact Or.resolve_left he (not_not.mpr hx))
  refine ⟨T,mT,hT,fun x hx he => ?_⟩
  have h := mt (hb x hx) he
  exact ⟨not_not.mp (not_or.mp h).1,not_or.mp (not_or.mp h).2⟩

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open Set

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical Shells
open Anchor (pre post)
open BarTest (band inside)
open CuttingPlanarity (past site_delta)

variable {n : Counts} {s ℓ : Time} {a b : Layer} {k : ℕ} {i : ℤ} {w : ℝ}
  {p : History}

/-- Each recorded action, including a stay, spends one step of depth.
After the first decision the next upper time is strictly excluded. -/
private lemma steps_chain (hn : regular n) (hquiet : ∀ z, ¬ ring n z s)
    {ds : List Decision} {W : Set Time} (hb : b ≤ post s)
    (hw : ∀ r, s < r → a ≤ pre r → r ∈ W)
    (hv : ds ∈ LineInput.paths (Anchor.axis n) none a b i) (hl : k ≤ ds.length) :
    chain n s k i W := by
  induction k generalizing a i ds W with
  | zero => trivial
  | succ k ih =>
    cases ds with
    | nil => simp at hl
    | cons d ds =>
      obtain ⟨hm,hd,x,hx,hreq⟩ := LineInput.head_mem hv
      obtain ⟨r,hr,rfl,he,_⟩ :=
        (Anchor.required hn (hd.trans (hb.trans (Anchor.post_zero s)))).mp hreq
      have hsr : s < r := by
        have h : -(r : ℝ) ≤ -(s : ℝ) :=
          Prod.Lex.monotone_fst _ _ (he.symm.le.trans (hd.trans hb))
        refine lt_of_le_of_ne (NNReal.coe_le_coe.mp (neg_le_neg_iff.mp h)) ?_
        rintro rfl
        exact hquiet i hr
      rw [chain]
      refine ⟨r,hw r hsr hx,0,by simp,by simpa using hr,d.move,?_,?_⟩
      · obtain ⟨lo,hi⟩ := LineInput.move_bound hm
        rw [Finset.mem_Icc]
        omega
      · rw [sub_zero]
        refine ih ?_ (LineInput.tail_mem hv) (Nat.le_of_succ_le_succ hl)
        intro t ht hpre
        exact ⟨ht,post_le_pre (he.symm.le.trans hpre)⟩

lemma steps_lt_depth (hn : good n) (hquiet : ∀ z, ¬ ring n z s)
    (hinside : BarTest.inside s ℓ a b) (hpath : path n a b p)
    (hchain : ¬ chain n s k p.start (Ioc s (s+ℓ))) : p.steps.length < k := by
  have hv : p.steps ∈ LineInput.paths (Anchor.axis n) none a b p.start := by
    rw [← hpath.2.1, ← hpath.2.2]
    exact hpath.1
  refine lt_of_not_ge fun hl => hchain (steps_chain hn.1 hquiet hinside.2.2 ?_ hv hl)
  intro r hr hu
  have h : -((s+ℓ : Time) : ℝ) ≤ -(r : ℝ) :=
    Prod.Lex.monotone_fst _ _ (hinside.2.1.trans hu)
  exact ⟨hr,NNReal.coe_le_coe.mp (neg_le_neg_iff.mp h)⟩

private lemma delta_bound {ds : List Decision} (ha : ∀ d ∈ ds, d.Allowed) :
    |CuttingPlanarity.delta ds| ≤ (ds.length : ℤ) := by
  induction ds with
  | nil => simp [CuttingPlanarity.delta]
  | cons d ds ih =>
    obtain ⟨lo,hi⟩ := LineInput.move_bound (ha d List.mem_cons_self)
    have ht := ih (fun e he => ha e (List.mem_cons_of_mem _ he))
    simp only [CuttingPlanarity.delta, List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one, abs_le] at ht ⊢
    omega

/-- The actual movement is at most one per decision. -/
lemma path_band_tight (hn : good n) (hquiet : ∀ z, ¬ ring n z s) (_hk : 1 ≤ k)
    (hinside : BarTest.inside s ℓ a b) (hpath : path n a b p) (hstart : p.start ∈ band i w)
    (hchain : ¬ chain n s k p.start (Ioc s (s+ℓ))) :
    ∀ c ∈ Icc a b, p.site c ∈ band i (w+k) := by
  have hlen := steps_lt_depth hn hquiet hinside hpath hchain
  intro c _
  have hd : |p.site c - p.start| ≤ (k : ℤ) := by
    rw [site_delta hpath.1.2.2.2.1, add_sub_cancel_left]
    refine (delta_bound (ds := past p.steps c) (fun d h => (hpath.1.2.2.2.2.1 d (List.mem_filter.mp h).1).1)).trans ?_
    have hl : (past p.steps c).length ≤ p.steps.length := List.length_filter_le _ _
    omega
  have hd' : |(p.site c : ℝ) - p.start| ≤ k := by exact_mod_cast hd
  change |(p.site c : ℝ) - i| ≤ w + k
  rw [add_comm w]
  exact (abs_sub_le _ (p.start : ℝ) _).trans (add_le_add hd' hstart)

/-- The larger band matches the strip in Cell.Slab.deep_local. -/
lemma path_band (hn : good n) (hquiet : ∀ z, ¬ ring n z s) (hk : 1 ≤ k)
    (hinside : BarTest.inside s ℓ a b) (hpath : path n a b p) (hstart : p.start ∈ band i w)
    (hchain : ¬ chain n s k p.start (Ioc s (s+ℓ))) :
    ∀ c ∈ Icc a b, p.site c ∈ band i (w + 4*k) := by
  intro c hc
  have ht : |(p.site c : ℝ) - i| ≤ w + k :=
    path_band_tight hn hquiet hk hinside hpath hstart hchain c hc
  change |(p.site c : ℝ) - i| ≤ w + 4*k
  exact ht.trans (by linarith only [show 0 ≤ (k : ℝ) by positivity])

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open Set Function

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical Shells
open Anchor (pre)
open BarTest (inside band fast twoFast)
open Cell (Bits ClockField SitePaths clocksOf fieldOf field_sites counts_mono left_near markOf)
open Cell.BoxRedraw (redraw)
open Cell.Competition (countsOf)

variable {n m : Counts} {s ℓ : Time} {p : History} {i : ℤ} {v w W g : ℝ}

/-- Only the departure site is queried by transfer. An interval in the
closed slab may include the decision at s, for which both records are quiet. -/
lemma inside_carry (hn : regular n) (hm : regular m)
    (hns : ∀ j, ¬ ring n j s) (hms : ∀ j, ¬ ring m j s)
    (eq : ∀ j ∈ band i W, ∀ t ∈ Ioc s (s + ℓ), ring n j t ↔ ring m j t)
    {a b : Layer} (hab : BarTest.inside s ℓ a b) (hp : path n a b p)
    (conf : ∀ c ∈ Icc p.first p.last, p.site c ∈ band i W) :
    path m a b p := by
  refine Anchor.transfer hn hm hab.1 hp ?_
  intro t ht ht'
  have h₁ : -(t : ℝ) ≤ -(s : ℝ) :=
    Prod.Lex.monotone_fst _ _ (ht'.trans hab.2.2)
  have h₂ : -((s + ℓ : Time) : ℝ) ≤ -(t : ℝ) :=
    Prod.Lex.monotone_fst _ _ (hab.2.1.trans ht)
  have hst : s ≤ t := NNReal.coe_le_coe.mp (neg_le_neg_iff.mp h₁)
  have hte : t ≤ s + ℓ := NNReal.coe_le_coe.mp (neg_le_neg_iff.mp h₂)
  rcases hst.eq_or_lt with he | he
  · subst t
    exact iff_of_false (hns _) (hms _)
  · have hc : pre t ∈ Icc p.first p.last :=
      ⟨hp.2.1.trans_le ht,((Anchor.pre_le_post t).trans ht').trans_eq hp.2.2.symm⟩
    exact eq _ (conf _ hc) t ⟨he,hte⟩

lemma fast_carry (hn : regular n) (hm : regular m)
    (hns : ∀ j, ¬ ring n j s) (hms : ∀ j, ¬ ring m j s)
    (eq : ∀ j ∈ band i W, ∀ t ∈ Ioc s (s + ℓ), ring n j t ↔ ring m j t)
    (conf : ∀ p, fast n v s ℓ i w g p → ∀ c ∈ Icc p.first p.last, p.site c ∈ band i W)
    (hf : fast n v s ℓ i w g p) : fast m v s ℓ i w g p := by
  have hc := conf p hf
  obtain ⟨a,b,hab,hp,hbeg,hpay⟩ := hf
  exact ⟨a,b,hab,inside_carry hn hm hns hms eq hab hp hc,hbeg,hpay⟩

/-- The two paths may have different time windows. Their intrinsic
separation is independent of the record's indexing of the clocks. -/
lemma twoFast_carry (hn : regular n) (hm : regular m)
    (hns : ∀ j, ¬ ring n j s) (hms : ∀ j, ¬ ring m j s)
    (eq : ∀ j ∈ band i W, ∀ t ∈ Ioc s (s + ℓ), ring n j t ↔ ring m j t)
    (conf : ∀ p, fast n v s ℓ i w g p → ∀ c ∈ Icc p.first p.last, p.site c ∈ band i W)
    (h₂ : twoFast n v s ℓ i w g) : twoFast m v s ℓ i w g := by
  obtain ⟨p,q,hd,fp,fq⟩ := h₂
  refine ⟨p,q,?_,fast_carry hn hm hns hms eq conf fp,fast_carry hn hm hns hms eq conf fq⟩
  have cp := conf p fp
  have cq := conf q fq
  obtain ⟨a,b,hab,hp,_,_⟩ := fp
  obtain ⟨c,d,hcd,hq,_,_⟩ := fq
  have hp' := inside_carry hn hm hns hms eq hab hp cp
  have hq' := inside_carry hn hm hns hms eq hcd hq cq
  exact (Anchor.keys_disjoint hm hab.1 hp' hcd.1 hq').mpr
    ((Anchor.keys_disjoint hn hab.1 hp hcd.1 hq).mp hd)

variable {a e : Time} {x y : ClockField}

/-- Redrawing S with the clocks of n copies all its rings on (a,e].
The count indices at those rings need not coincide. -/
lemma redraw_rings (hx : SitePaths x) (hn : regular n) (B : Bits)
    (S : Set ℤ) (hae : a ≤ e) :
    ∀ j ∈ S, ∀ t ∈ Ioc a e, ring n j t ↔
      ring (countsOf (redraw S a e x (fieldOf n B))) j t := by
  intro j hj t ht
  let z := redraw S a e x (fieldOf n B)
  have eq (r : Mark) : fires n (Cell.marks B) j t r ↔
      fires (countsOf z) (Cell.marks (markOf z)) j t r :=
    Cell.Slab.redraw_fires hae hx hn B hj ht r
  constructor
  · intro h
    exact ((eq (Cell.marks B (j,leftLim (n j) t))).mp ⟨h,rfl⟩).1
  · intro h
    exact ((eq (Cell.marks (markOf z) (j,leftLim (countsOf z j) t))).mpr ⟨h,rfl⟩).1

/-- At the lower boundary the clocks still belong to the exterior record. -/
lemma redraw_quiet (hx : SitePaths x) (hy : SitePaths y)
    (hxa : ∀ j, ¬ ring (countsOf x) j a) (S : Set ℤ) (hae : a ≤ e) :
    ∀ j, ¬ ring (countsOf (redraw S a e x y)) j a := by
  intro j h
  have hz : SitePaths (redraw S a e x y) := Cell.Slab.redraw_sites hae hx hy
  have eq : ∀ r ≤ a, countsOf (redraw S a e x y) j r = countsOf x j r := fun r hr =>
    congrArg₂ (· + ·) (Cell.Slab.redraw_before hae hx _ hr) (Cell.Slab.redraw_before hae hx _ hr)
  obtain ⟨q₁,h₁,g₁⟩ := left_near (counts_mono hz j) h.1
  obtain ⟨q₂,h₂,g₂⟩ := left_near (counts_mono hx j) h.1
  have hq : max q₁ q₂ < a := max_lt h₁ h₂
  refine hxa j ⟨h.1,?_⟩
  rw [← g₂ _ (le_max_right _ _) hq, ← eq _ hq.le, g₁ _ (le_max_left _ _) hq, ← eq a le_rfl]
  exact h.2

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

open Shells Filter
open BarTest (returns fast twoFast band)
open Cell (Bits ClockField fieldOf clocksOf SitePaths field_sites)
open Cell.Competition (countsOf)
open Cell.SpatialTest (box IsLocal)
open Cell.BoxRedraw (redraw strip local_hull)
open Cell.Slab (near box_strip strip_mono deep_local redraw_sites region_redraw)

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {s ℓ : Time} {i : ℤ} {w k : ℕ} {b v : ℝ}

/-- The inner positive event only sees the resampled band. The outer
exception has room for all paths from that band on the closed slab,
including their possible first and last instantaneous departures. -/
lemma win_set (hc : MarkedClocks 1 P N (fun _ => full)) (hℓ : 0 < ℓ)
    (hk : 73 * (ℓ : ℝ) ≤ k) {F : Set ClockField} {e : ℝ≥0∞}
    (loc : IsLocal (box (s+ℓ) ℓ i w) F)
    (hF : ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (N' : Ω' → Counts), Clocks P' N' →
      (∀ᵐ x ∂P', fieldOf (N' x) full ∈ F → returns (N' x) s ℓ i w ((v+b) * ℓ)) ∧
      P' {x | twoFast (N' x) v s ℓ i w (0.995 * b * ℓ)} ≤ e ∧
      P' {x | ∃ p, fast (N' x) v s ℓ i w (3 * b * ℓ) p} ≤ e) :
    ∃ V : Set ClockField, IsLocal (box (s+ℓ) ℓ i (w+4*k)) V ∧
      P {x | fieldOf (N x) full ∈ V} ≤
        e + e + ((2*w+1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(ℓ : ℝ))) ∧
      ∀ (n : Counts) (M : Bits), good n → (∀ j, ¬ ring n j s) → fieldOf n M ∈ F \ V →
        returns n s ℓ i w ((v+b) * ℓ) ∧
        (¬ twoFast n v s ℓ i w (0.995 * b * ℓ)) ∧
        ¬ ∃ p, fast n v s ℓ i w (3 * b * ℓ) p := by
  have hs : s ≤ s+ℓ := le_self_add
  have hℓ' := NNReal.coe_pos.mpr hℓ
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (fun he => by
    rw [he,Nat.cast_zero] at hk
    linarith)
  rw [box_strip] at loc ⊢
  let S := near i (w+4*k)
  have hloc : IsLocal (strip S s (s+ℓ)) F := by
    apply loc.mono
    apply strip_mono
    exact fun x hx => le_trans (show |(x : ℝ) - i| ≤ w from hx)
      (le_add_of_nonneg_right (by positivity))
  obtain ⟨T₁,m₁,p₁,f₁⟩ := return_hull hc loc.measurableSet
    (s := s) (ℓ := ℓ) (i := i) (w := w) (v := v) (b := b)
    (fun _ _ _ _ _ h => (hF _ _ _ h).1)
  obtain ⟨T₂,m₂,p₂,f₂⟩ := fast_hull hc (s := s) (ℓ := ℓ) (i := i)
    (w := w) (v := v) (b := b) (e := e) (fun _ _ _ _ _ h => (hF _ _ _ h).2)
  obtain ⟨D,ld,pd,fd⟩ := local_hull hc S hs (m₁.union m₂)
  obtain ⟨E,le',fe,pe⟩ := deep_local.{u} hs i w k hℓ' (by simp) hk
  refine ⟨D ∪ E,ld.union le',?_,?_⟩
  · have hd : P {x | fieldOf (N x) full ∈ D} ≤ e+e := pd.trans
      ((measure_union_le _ _).trans ((add_le_add p₁ p₂).trans (by rw [zero_add])))
    exact (measure_union_le _ _).trans (add_le_add hd (pe _ Ω P _ _ hc))
  intro n M hn hquiet hwin
  obtain ⟨hf,hno⟩ := hwin
  have hd : fieldOf n M ∉ D := fun h => hno (.inl h)
  have hdeep := fe n M hn.1 fun h => hno (.inr h)
  obtain ⟨x,hx,hr,hq⟩ := ((not_eventually.mp (mt (fd (fieldOf n M)) hd)).and_eventually
    ((regular_ae hc.1).and (ae_all_iff.mpr fun j => Cell.quiet_at hc.1 j s))).exists
  let X := fieldOf (N x) full
  let Y := redraw S s (s+ℓ) X (fieldOf n M)
  have mx : SitePaths X := field_sites hr full
  have mn := field_sites hn.1 M
  have my : SitePaths Y := redraw_sites hs mx mn
  have hy : Y ∈ F := (hloc.agree (region_redraw hs mx mn)).mpr hf
  have hyq := redraw_quiet mx mn
    (show ∀ j, ¬ ring (countsOf X) j s by rw [show countsOf X = N x from Cell.Competition.countsOf_field hr full]; exact hq) S hs
  have hret := f₁ Y my hy (fun g => hx (.inl g))
  obtain ⟨hm,h₂,h₁⟩ := f₂ Y my (fun g => hx (.inr g))
  have eq := redraw_rings mx hn.1 M S hs
  have conf (g : ℝ) (p : History) (hp : fast n v s ℓ i w g p) :
      ∀ c ∈ Icc p.first p.last, p.site c ∈ band i (w+4*k) := by
    obtain ⟨a,b',hi,hp,hw,_⟩ := hp
    have hy' : |p.start - i| ≤ (w : ℤ) := by
      exact_mod_cast (show |(p.start : ℝ) - i| ≤ w from hw)
    rw [hp.2.1,hp.2.2]
    exact path_band hn hquiet hk1 hi hp hw (hdeep _ hy')
  refine ⟨?_,fun h => h₂ (twoFast_carry hn.1 hm hquiet hyq eq (conf _) h),?_⟩
  · obtain ⟨p,hp,hb,he,hconf,hpay⟩ := hret
    refine ⟨p,?_,hb,he,hconf,hpay⟩
    refine Anchor.transfer hm hn.1 (Anchor.span_pre hs) hp ?_
    intro z h₁' h₂'
    have hz₁ := post_le_pre h₂'
    have hz₂ : -((s+ℓ : Time) : ℝ) ≤ -(z : ℝ) := Prod.Lex.monotone_fst _ _ h₁'
    have hband := hconf _ (Anchor.on_path hp (.inl rfl) ⟨h₁',(Anchor.pre_le_post _).trans h₂'⟩)
    exact (eq _ (le_trans (show |(p.site (Anchor.pre z) : ℝ) - i| ≤ w from hband)
      (le_add_of_nonneg_right (by positivity))) z
      ⟨hz₁,NNReal.coe_le_coe.mp (neg_le_neg_iff.mp hz₂)⟩).symm
  · rintro ⟨p,hp⟩
    exact h₁ ⟨p,fast_carry hn.1 hm hquiet hyq eq (conf _) hp⟩

end TetrominoDeposition.Sh.Upright.IntegerContacts

end
