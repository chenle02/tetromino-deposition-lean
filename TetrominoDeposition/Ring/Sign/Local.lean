/-
Le Chen. A large ring agrees with the line near a fixed site, for every mark. For T:ring-sign,
the limit of the ring at a fixed time: Book, Chapter 13. The ring reads the marks of its own
sites, so both evolutions use the same launches near the site.
-/
module

public import TetrominoDeposition.Ring.Sign.Window
public import TetrominoDeposition.Ring.Lift.Period
public import TetrominoDeposition.Ring.SplitRanks

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring.Sign

open Graphical Lift

/-- The k-th letter, with the mark of its own site. -/
def ownLetter (M : ℕ) [NeZero M] (n : Counts) (b : Marks) (k : ℕ) : Letter M :=
  let a := anchor (sites M n)
  (a k, readRow (fun j => ((a j).val : ℤ)) b k)

/-- The heights of the ring at time t. -/
def own (M : ℕ) [NeZero M] (n : Counts) (b : Marks) (t : Time) : Surface M :=
  height (ownLetter M n b) (total (sites M n) t)

section Path

variable {M : ℕ} [NeZero M] {m n : Counts} {r b : Marks} {T u s t : Time} {x : ℤ} {k : ℕ}

lemma own_jump {i : ZMod M} (hm : regular m) (hr : ring m i.val t) (r : Marks) :
    ownLetter M m r (prior (sites M m) t) = (i, r (i.val, leftLim (m i.val) t)) := by
  have he := anchor_jump (i := i) hm hr
  simp only [ownLetter, readRow, int_earlier _ _ he, prior_rank hm hr.1, he]

lemma own_cut (h : Lift.Cut M m T u s) (hm : regular m) {i : ZMod M} (hi : ring m i.val u)
    (r : Marks) : own M m r T = launch (own M m r s) (i, r (i.val, leftLim (m i.val) u)) := by
  have e := own_jump hm hi r
  rw [h.prior_eq hm] at e
  simp only [own, height, h.total_eq hm hi, List.range_succ, List.map_append, List.map_singleton,
    run, List.foldl_append, List.foldl_cons, List.foldl_nil, e]

/-- The site clock and its row of marks coincide. -/
def Same (M : ℕ) (m : Counts) (r : Marks) (n : Counts) (b : Marks) (x : ℤ) : Prop :=
  m (rep M x) = n x ∧ ∀ j, r (rep M x, j) = b (x, j)

/-- The sites within 4k of x coincide. -/
def Close (M : ℕ) (m : Counts) (r : Marks) (n : Counts) (b : Marks) (x : ℤ) (k : ℕ) : Prop :=
  ∀ z, |z-x| ≤ 4 * (k:ℤ) → Same M m r n b z

omit [NeZero M] in
lemma Same.jump (h : Same M m r n b x) (t : Time) : ring m (rep M x) t ↔ ring n x t := by
  rw [ring, ring, h.1]

omit [NeZero M] in
lemma near_cover {y z : ℤ} (hz : |z-y| ≤ 4) (h : Close M m r n b y (k+1)) :
    Close M m r n b z k := by
  intro w hw
  refine h w ?_
  rw [abs_le] at *
  push_cast
  omega

/-- An anchor of a launch that covers x is within 3 of x. -/
lemma cover_near {a : ℤ} {g : Mark} (h : x - a ∈ footprint g) : 0 ≤ x - a ∧ x - a ≤ 3 :=
  Finset.mem_Icc.mp (footprint_range _ _ h)

lemma silent_before (h : Lift.Cut M m T u s) (hm : regular m) (hc : Close M m r n b x 1)
    {t : Time} (h₁ : s < t) (h₂ : t < u) : ¬ cover n b x t := by
  rintro ⟨a, g, ⟨hr, -⟩, hf⟩
  have ha := cover_near hf
  have hs := hc a (by rw [abs_le]; push_cast; omega)
  exact h₁.not_ge (h.early (i := (a : ZMod M)) hm ((hs.jump t).mpr hr) h₂)

lemma silent_after (h : Lift.Cut M m T u s) (hm : regular m) (hc : Close M m r n b x 1)
    {t : Time} (h₁ : u < t) (h₂ : t ≤ T) : ¬ cover n b x t := by
  rintro ⟨a, g, ⟨hr, -⟩, hf⟩
  have ha := cover_near hf
  have hs := hc a (by rw [abs_le]; push_cast; omega)
  exact h₁.not_ge (h.latest (i := (a : ZMod M)) hm ((hs.jump t).mpr hr) h₂)

lemma real_raise {g : Mark} {j : ℤ} (hj : j ∈ footprint g) {v : Profile ℝ} {h : Profile ℕ}
    (e : ∀ c ∈ readers g, v c = h c) : Cell.realStep g j v = raise g j h := by
  obtain ⟨⟨c, hc, he⟩, hm⟩ := Cell.real_row hj v
  obtain ⟨⟨d, hd, hf⟩, hb⟩ := raise_max g j h
  apply le_antisymm
  · rw [← he]
    simp only
    rw [e c hc]
    exact_mod_cast hb c hc
  · refine le_trans ?_ (hm (mem_image_of_mem _ hd))
    rw [e d hd]
    exact_mod_cast hf.le

lemma left_value {H : Time → Profile ℕ} {y : ℤ} (hs : s < u) (h : ∀ t, s < t → t < u → H t y = H s y) :
    leftLim (fun t => H t y) u = H s y := by
  have : (nhdsWithin u (Iio u)).NeBot := nhdsLT_neBot_of_exists_lt ⟨s, hs⟩
  refine leftLim_eq_of_tendsto ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hs] with t ht
  exact (h t ht.1 ht.2).symm

/-- **Local agreement.** If no chain of depth k starts at x, the ring and the line have one
height at x. Induct on the number of launches on the ring. -/
theorem own_local (hM : 5 ≤ M) (hm : regular m) {H : Time → Profile ℕ}
    (hH : Solution raise n b 0 0 H) (hc : Close M m r n b x k)
    (hd : ¬ chain n 0 k x (Ioc 0 T)) : own M m r T x = H T x := by
  generalize hj : total (sites M m) T = j
  induction j generalizing T x k with
  | zero =>
    cases k with
    | zero => exact (hd trivial).elim
    | succ k =>
      have h₀ : H T x = 0 := by
        have := hH.2.2.1 x 0 T le_rfl bot_le ?_
        · rw [← this, hH.1 0 le_rfl]; rfl
        · rintro t ht ⟨a, g, ⟨hr, -⟩, hf⟩
          have ha := cover_near hf
          have hs := hc a (by rw [abs_le]; push_cast; omega)
          have hr' : ring m ((a : ZMod M).val) t := (hs.jump t).mpr hr
          have h₁ := total_mono M hm ht.2
          have h₂ := total_jump (i := (a : ZMod M)) hm hr'
          omega
      rw [h₀, own, hj]
      simp [height, run]
  | succ j ih =>
    cases k with
    | zero => exact (hd trivial).elim
    | succ k =>
    obtain ⟨u, s, cut, i, hi⟩ := last_cut hm (show 0 < total (sites M m) T by omega)
    have hs := Nat.succ.inj ((cut.total_eq hm hi).symm.trans hj)
    have hu : u ∈ Ioc 0 T := ⟨hi.1, cut.le⟩
    have near1 : Close M m r n b x 1 := fun z hz => hc z (hz.trans (by push_cast; omega))
    let g := r (i.val, leftLim (m i.val) u)
    have hw : Landing.width g < M := by
      have hb : ∀ g : Mark, Landing.width g ≤ 4 := by decide
      have := hb g
      omega
    rw [own_cut cut hm hi]
    by_cases hx : ∃ c ∈ footprint g, i + (c : ZMod M) = x
    · obtain ⟨c, hcf, hcx⟩ := hx
      let a : ℤ := x - c
      have hca : x - a = c := by simp [a]
      have ha := cover_near (x := x) (a := a) (g := g) (by rw [hca]; exact hcf)
      have hsame := hc a (by rw [abs_le]; push_cast; omega)
      have hia : i = (a : ZMod M) := by
        simp only [a, Int.cast_sub]
        rw [← hcx]
        ring
      have hrep : ((i.val : ℕ) : ℤ) = rep M a := by rw [hia]; rfl
      have hra : ring n a u := by
        rw [hrep] at hi
        exact (hsame.jump u).mp hi
      have hga : b (a, leftLim (n a) u) = g := by
        simp only [g]
        rw [hrep, hsame.1, hsame.2]
      -- the line
      have e₁ : H T x = H u x := (hH.2.2.1 x u T bot_le cut.le fun t ht =>
        silent_after cut hm near1 ht.1 ht.2).symm
      have e₂ : H u x = raise g c (fun d => leftLim (fun t => H t (a+d)) u) := by
        have := hH.2.2.2 u hi.1 a g ⟨hra, hga⟩ c hcf
        rwa [show a + c = x by simp [a]] at this
      have hstep (d : ℤ) (hdr : d ∈ readers g) :
          ¬ chain n 0 k (a+d) (Ioo 0 u) := by
        intro hch
        refine hd ⟨u, hu, c, footprint_range _ _ hcf, hra, d, readers_range hdr, ?_⟩
        exact hch
      have hk : k ≠ 0 := by
        rintro rfl
        obtain ⟨d, hdr, -⟩ := (raise_max g c 0).1
        exact hstep d hdr trivial
      have child (d : ℤ) (hdr : d ∈ readers g) : Close M m r n b (a+d) k := by
        have := child_distance (x := x) (a := a) (g := g) (c := d) (by rw [hca]; exact hcf) hdr
        exact near_cover this hc
      have hleft (d : ℤ) (hdr : d ∈ readers g) :
          leftLim (fun t => H t (a+d)) u = H s (a+d) := by
        refine left_value cut.lt fun t h₁ h₂ => ?_
        refine (hH.2.2.1 (a+d) s t bot_le h₁.le fun v hv => ?_).symm
        exact silent_before cut hm (fun z hz => child d hdr z
          (hz.trans (by have : 1 ≤ k := by omega
                        push_cast; omega))) hv.1 (hv.2.trans_lt h₂)
      rw [e₁, e₂, ← hcx, on_foot (a := (i, g)) hw hcf]
      refine real_raise hcf fun d hdr => ?_
      rw [hleft d hdr, ← ih (child d hdr) (fun e => hstep d hdr
        (chain_mono e fun _ ht => ⟨ht.1, ht.2.trans_lt cut.lt⟩)) hs]
      congr 1
      rw [hia]
      push_cast
      rfl
    · push Not at hx
      rw [off_foot (i, g) _ x hx]
      have e : H s x = H T x := by
        refine hH.2.2.1 x s T bot_le (cut.lt.le.trans cut.le) fun t ht hcov => ?_
        rcases lt_trichotomy t u with h | rfl | h
        · exact silent_before cut hm near1 ht.1 h hcov
        · obtain ⟨a, g', ⟨hra, hga⟩, hf⟩ := hcov
          have ha := cover_near hf
          have hsame := hc a (by rw [abs_le]; push_cast; omega)
          have hr' := (hsame.jump t).mpr hra
          have hia : rep M a = i.val := by
            by_contra hne
            exact hr'.2.ne (((hm i.val).2.2.2.2 t hi).2 _ hne).symm
          have hg : g' = g := by
            simp only [g]
            rw [← hia, hsame.1, hsame.2]
            exact hga.symm
          have hia' : i = (a : ZMod M) := ZMod.val_injective M (Int.ofNat_inj.mp hia.symm)
          refine hx (x-a) (hg ▸ hf) ?_
          rw [hia']
          push_cast
          ring
        · exact silent_after cut hm near1 h ht.2 hcov
      rw [← e]
      exact ih hc (fun e => hd (chain_mono e (Ioc_subset_Ioc_right (cut.lt.le.trans cut.le)))) hs

end Path

/-- Relabel the marks as the clocks. -/
def relabel (M : ℕ) (b : Marks) : Marks := fun p => b (centre M p.1, p.2)

lemma relabel_close (n : Counts) (b : Marks) (x : ℤ) (k : ℕ) (M : ℕ) [NeZero M]
    (hM : 2*(x.natAbs + 4*k) < M) : Close M (counters M n) (relabel M b) n b x k := by
  intro z hz
  have h : 2 * |z| < (M:ℤ) := by
    rw [abs_le] at hz
    rcases abs_cases z with hh | hh <;> omega
  simp only [Same, counters, comp_apply, relabel, centre_rep h, and_self, implies_true]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Counts} {B : Ω → Marks}
  {μ : Measure Mark}

lemma relabel_inputs (M : ℕ) (h : Inputs μ P N B) :
    Inputs μ P (counters M ∘ N) (relabel M ∘ B) := by
  have mc : Measurable (counters M) := Measurable.of_eval fun i => measurable_pi_apply _
  have mb : Measurable (relabel M) := Measurable.of_eval fun p => measurable_pi_apply _
  have hi : Injective (fun p : ℤ × ℕ => (centre M p.1, p.2)) :=
    fun p q he => Prod.ext ((centre_inv M).injective (Prod.mk.inj he).1) (Prod.mk.inj he).2
  obtain ⟨⟨hm, hr, hx, hj, hl⟩, hb, hnb, hu, hv⟩ := h
  exact ⟨⟨mc.comp hm, hr.mono fun ω hw i => hw (centre M i),
    hx.precomp (centre_inv M).injective, fun i => hj (centre M i), fun i => hl (centre M i)⟩,
    mb.comp hb, hnb.comp mc mb, hu.precomp hi, fun p => hv (centre M p.1, p.2)⟩

/-- The letters with the marks of their own sites are independent of the total count. -/
lemma own_law [IsProbabilityMeasure P] [IsProbabilityMeasure μ] (M : ℕ) [NeZero M] (h : Inputs μ P N B) :
    let K := total ∘ (sites M ∘ N)
    let X := fun ω => ownLetter M (N ω) (B ω)
    Measurable K ∧ IID P (letterLaw M μ) X ∧ IndepFun K X P := by
  have mk := (total_meas M).comp (sites_meas M)
  have ma := (anchor_meas M).comp (sites_meas M)
  have ms : Measurable (fun n : Counts => fun k => ((anchor (sites M n) k).val : ℤ)) := by
    have mv : Measurable (fun i : ZMod M => (i.val : ℤ)) := measurable_of_countable _
    exact Measurable.of_eval fun _ => mv.comp ma.eval
  obtain ⟨ha, ia⟩ := uniform_anchors M h
  obtain ⟨hb, ib⟩ := readRow_law h.1.1 ms h.2.1 h.2.2.2.1 h.2.2.2.2 h.2.2.1
  exact ⟨mk.comp h.1.1, split_join (mk.comp h.1.1) ha hb ia
    (ib.comp (mk.prodMk ma) measurable_id)⟩

end TetrominoDeposition.Ring.Sign
