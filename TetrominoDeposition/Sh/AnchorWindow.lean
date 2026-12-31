/- Le Chen. T:sh-order. -/
module

public import TetrominoDeposition.Sh.AnchorValues

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Anchor

open Graphical Cell

variable {n : Counts} {ρ : ℝ} {w : Window} {x y z : ℤ} {s s' t : Time}

/-- A route depends only on the rings near its output. -/
lemma route_move {K c q : ℤ} {W W' : Set Time} {cs : List ℤ}
    (h : Route n (marks full) s y W cs x q) (hl : |y-c| + cs.length ≤ K)
    (hs : ∀ z, |z-c| ≤ K → ∀ u, ring n z u → (s < u ↔ s' < u))
    (hw : ∀ z, |z-c| ≤ K → ∀ u, ring n z u → (u ∈ W ↔ u ∈ W')) :
    Route n (marks full) s' y W' cs x q := by
  induction h generalizing W' with
  | @stop y W no =>
    have hy : |y-c| ≤ K := by simpa using hl
    exact .stop fun u hu hc => no u ((hw y hy u (cover_iff.mp hc)).mpr hu) hc
  | @step y W u a g e rest x k hu fire hit last read tail ih =>
    have hy : |y-c| ≤ K := by
      have := Int.natCast_nonneg (n := (e :: rest).length)
      linarith
    have hit' := hit
    rw [← fire.2,marks,(cell_data _).1,Finset.mem_singleton,sub_eq_zero] at hit'
    subst hit'
    have he : |e| ≤ 1 := by
      have hr := read
      rw [← fire.2,marks,(cell_data _).2.1] at hr
      simp only [full,ite_true,Finset.mem_insert,Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> simp
    refine .step ((hw y hy u fire.1).mp hu) fire hit
      (fun v hv hc => last v ((hw y hy v (cover_iff.mp hc)).mpr hv) hc) read (ih ?_ ?_)
    · have h1 : |y + e - c| ≤ |y-c| + |e| := by
        rw [show y + e - c = (y-c) + e by ring]
        exact abs_add_le _ _
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at hl
      linarith
    · intro z hz r hr
      simp only [mem_Ioo,hs z hz r hr]

lemma series_start {J C : Finset ℤ} (hs : s ≤ s') {k : ℕ} {W : Set Time}
    (h : series n s' J C k y W) : series n s J C k y W := by
  induction k generalizing y W with
  | zero => trivial
  | succ k ih =>
    obtain ⟨u,hu,j,hj,hr,c,hc,ht⟩ := h
    exact ⟨u,hu,j,hj,hr,c,hc,series_mono (ih ht) (Ioo_subset_Ioo_left hs)⟩

/-- Times that decrease to the two ends of a window. -/
def tick (k : ℕ) (t : Time) : Time := (⌈t * (k+1)⌉₊ : Time) / (k+1)

lemma tick_ge (k : ℕ) (t : Time) : t ≤ tick k t :=
  (le_div_iff₀ (by positivity)).mpr (Nat.le_ceil _)

lemma tick_mono (k : ℕ) : Monotone (tick k) := fun a b h => by
  unfold tick
  gcongr

lemma tick_limit (t : Time) : Tendsto (fun k => tick k t) atTop (𝓝 t) := by
  have hu (k : ℕ) : tick k t ≤ t + 1 / (k+1) := by
    unfold tick
    rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hz : Tendsto (fun k : ℕ => t + 1 / ((k : Time)+1)) atTop (𝓝 (t+0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at hz
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun k => tick_ge k t) hu

def tickWindow (k : ℕ) (w : Window) : Window :=
  ⟨(tick k w.val.1,tick k w.val.2),tick_mono k w.property⟩

/-- For good clocks the value of each pair is constant just after the ends of a window. -/
lemma pair_right (hn : good n) (he : exactDepth n) (w : Window) (x y : ℤ) :
    ∀ᶠ k in atTop, pairValue ρ n (tickWindow k w) x y = pairValue ρ n w x y := by
  obtain ⟨⟨s,t⟩,hst⟩ := w
  let D := extent (seek .output n {0} {-1,0,1} s (t+1) y)
  let R := {u | ∃ z ∈ Icc (y-(D:ℤ)) (y+D), u ≤ t+1 ∧ ring n z u}
  have hR : R.Finite := by
    refine ((finite_Icc (y-(D:ℤ)) (y+D)).biUnion fun z _ => (hn.1 z).2.2.2.1 (t+1)).subset ?_
    rintro u ⟨z,hz,hu⟩
    exact mem_biUnion hz hu
  have near (a : Time) : ∀ᶠ k in atTop, ∀ u ∈ R, (a < u ↔ tick k a < u) := by
    refine (eventually_all_finite hR).mpr fun u _ => ?_
    by_cases h : a < u
    · filter_upwards [(tick_limit a).eventually (gt_mem_nhds h)] with k hk
      exact ⟨fun _ => hk,fun _ => h⟩
    · exact Eventually.of_forall fun k => ⟨fun h' => (h h').elim,
        fun h' => (h ((tick_ge k a).trans_lt h')).elim⟩
  have hone : ∀ᶠ k in atTop, tick k t ≤ t+1 :=
    ((tick_limit t).eventually (gt_mem_nhds (lt_add_of_pos_right t one_pos))).mono
      fun _ h => h.le
  filter_upwards [near s,near t,hone] with k h₁ h₂ h₃
  have hs0 := tick_ge k s
  have ht0 := tick_ge k t
  have ring' {z u} (hz : |z-y| ≤ (D:ℤ)) (hu : u ≤ t+1) (hr : ring n z u) : u ∈ R := by
    rw [abs_le] at hz
    exact ⟨z,⟨by omega,by omega⟩,hu,hr⟩
  have hs {z} (hz : |z-y| ≤ (D:ℤ)) {u} (hr : ring n z u) : s < u ↔ tick k s < u := by
    rcases le_total u (t+1) with hu | hu
    · exact h₁ u (ring' hz hu hr)
    · have a : tick k s ≤ tick k t := tick_mono k hst
      have b : s ≤ t := hst
      have c : tick k s ≤ u := a.trans (h₃.trans hu)
      rcases hu.lt_or_eq with hu | hu
      · exact iff_of_true (b.trans_lt ((lt_add_of_pos_right t one_pos).trans hu))
          (a.trans_lt (h₃.trans_lt hu))
      · exact h₁ u (ring' hz hu.symm.le hr)
  have hw {z} (hz : |z-y| ≤ (D:ℤ)) {u} (hr : ring n z u) :
      u ∈ Ioc s t ↔ u ∈ Ioc (tick k s) (tick k t) := by
    rcases le_total u (t+1) with hu | hu
    · have a := h₂ u (ring' hz hu hr)
      rw [mem_Ioc,mem_Ioc,hs hz hr]
      exact and_congr_right fun _ => by rw [← not_lt,a,not_lt]
    · rcases hu.lt_or_eq with hu | hu
      · exact iff_of_false
          (fun h => (h.2.trans_lt ((lt_add_of_pos_right t one_pos).trans hu)).false)
          (fun h => (h.2.trans_lt (h₃.trans_lt hu)).false)
      · have a := h₂ u (ring' hz hu.symm.le hr)
        rw [mem_Ioc,mem_Ioc,hs hz hr]
        exact and_congr_right fun _ => by rw [← not_lt,a,not_lt]
  have short {a c : Time} (ha : s ≤ a) (hc : c ≤ t+1) {cs q}
      (h : Route n (marks full) a y (Ioc a c) cs x q) : |y-y| + (cs.length : ℤ) ≤ D := by
    have h' : seek .output n {0} {-1,0,1} s (t+1) y cs.length :=
      series_mono (series_start ha (route_search (cell_fit full) h .output))
        (Ioc_subset_Ioc ha hc)
    have := (he .output {0} {-1,0,1} s (t+1) (hst.trans le_self_add) y cs.length).mp h'
    simpa using this
  unfold pairValue
  congr 1
  apply pair_congr
  ext v
  refine exists_congr fun cs => and_congr_left fun _ => exists_congr fun q => ?_
  constructor
  · intro h
    exact route_move h (short hs0 h₃ h) (fun z hz u hr => (hs hz hr).symm)
      fun z hz u hr => (hw hz hr).symm
  · intro h
    exact route_move h (short le_rfl le_self_add h) (fun z hz u hr => hs hz hr)
      fun z hz u hr => hw hz hr

end TetrominoDeposition.Sh.Anchor
