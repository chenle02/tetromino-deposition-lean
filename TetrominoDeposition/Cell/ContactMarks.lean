/-
Le Chen. The contact times of a field, as a measurable set of fields and times, and the cut as
a gate on the prefix. Book, Chapter 15. The set is read from finite words. At every field of
good clocks, and not only almost surely, it is the set of contacts, so it can be read at a
changed field.
After resampling some clocks, we look for a contact from the original sample near the last
contact in the new sample. This idea comes from Two sources and the fluctuation scale in planar
first-passage percolation, a manuscript of the FPP-fluctuations project, and from
Section 5 of the Hexagon preprint Fluctuations and curvature in planar first-passage percolation
contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.LateReturnWinner
public import TetrominoDeposition.Cell.LateChangeGate
public import TetrominoDeposition.Cell.ContactLastAge
public import TetrominoDeposition.Cell.PriceCountClosure

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell.ContactMarks

open Graphical IncrementSupply Competition Redraw LateReturn

/-- Contact at the time z, read from the field in all large boxes. -/
def hit (t : Time) (y a : ℤ) (h : ℝ) (z : Time) : Set ClockField :=
  {x | ∀ᶠ q : ℕ in atTop, Near (score (race x t z y a q).original) (race x t z y a q).cut
    (reward x z q) h}

lemma eventually_meas {X : Type*} [MeasurableSpace X] {A : ℕ → Set X}
    (hA : ∀ q, MeasurableSet (A q)) : MeasurableSet {x | ∀ᶠ q in atTop, x ∈ A q} := by
  have e : {x | ∀ᶠ q in atTop, x ∈ A q} = ⋃ m : ℕ, ⋂ q : ℕ, ⋂ (_ : m ≤ q), A q := by
    ext x
    simp only [mem_ofPred_eq, eventually_atTop, mem_iUnion, mem_iInter]
  rw [e]
  exact MeasurableSet.iUnion fun m => MeasurableSet.iInter fun q =>
    MeasurableSet.iInter fun _ => hA q

lemma hit_meas (t : Time) (y a : ℤ) (h : ℝ) (z : Time) : MeasurableSet (hit t y a h z) :=
  eventually_meas fun q => measurableSet_setOfPred.2
    (read_meas t z y a q fun p r => Near (score p.original) p.cut r h)

lemma settled {C : Prop} {A : ℕ → Prop} (h : ∀ᶠ q in atTop, (A q ↔ C)) :
    (∀ᶠ q in atTop, A q) ↔ C := by
  rw [eventually_congr h]
  exact Filter.eventually_const

variable {n : Counts} {s t : Time} {y : ℤ}

lemma hit_iff (hn : good n) (hst : s ≤ t) (hy : 1 ≤ y) (B : Bits) (a : ℤ) (h : ℝ) :
    fieldOf n B ∈ hit t y a h s ↔ Contact n (marks B) t s y a h := by
  rw [← near_contact hn hst]
  refine settled ?_
  filter_upwards [stable_race hn hst B hy a,
    (near_local h).eventually (joint_support hn hst (marks B) y a) (cut n (marks B) t s y a)
      (fun j => (rest_line hn B s j).2)] with q h₁ h₂
  rw [h₁.1, h₁.2, reward, fieldWord_box _ _ hn.1, ← raw_word _ _ hn.1]
  exact h₂

/-- The pairs of a field and a time of contact in (0, t). -/
def times (t : Time) (y a : ℤ) (h : ℝ) : Set (ClockField × ℝ) :=
  {p | p.2 ∈ Ioo (0:ℝ) t ∧ ∀ᶠ j in atTop, p.1 ∈ hit t y a h (above j p.2).toNNReal}

lemma times_meas (t : Time) (y a : ℤ) (h : ℝ) : MeasurableSet (times t y a h) := by
  refine (measurable_snd measurableSet_Ioo).inter
    (eventually_meas (A := fun j => {p : ClockField × ℝ | p.1 ∈ hit t y a h (above j p.2).toNNReal})
      fun j => ?_)
  have h1 : Measurable fun s : ℝ => ⌊s * 2^j⌋ :=
    Int.measurable_floor.comp (show Measurable fun s : ℝ => s * 2^j by fun_prop)
  have e : {p : ClockField × ℝ | p.1 ∈ hit t y a h (above j p.2).toNNReal} =
      ⋃ m : ℤ, hit t y a h (((m:ℝ)+1)/2^j).toNNReal ×ˢ {s : ℝ | ⌊s * 2^j⌋ = m} := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, mem_prod, above]
    exact ⟨fun k => ⟨_,k,rfl⟩, fun ⟨m,k,e⟩ => by rw [e]; exact k⟩
  rw [e]
  exact MeasurableSet.iUnion fun m => (hit_meas _ _ _ _ _).prod (h1 (measurableSet_singleton m))

/-- At a field of good clocks the set is the set of all contacts in (0, t). -/
lemma times_iff (hn : good n) (hy : 1 ≤ y) (B : Bits) (a : ℤ) (h : ℝ) {r : ℝ}
    (hr : r ∈ Ioo (0:ℝ) t) :
    (fieldOf n B,r) ∈ times t y a h ↔ Contact n (marks B) t r.toNNReal y a h := by
  have hrt : r.toNNReal < t := (Real.toNNReal_lt_iff_lt_coe hr.1.le).mpr hr.2
  have hu : Tendsto (fun j => (above j r).toNNReal) atTop (𝓝[>] r.toNNReal) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_real_toNNReal.tendsto r).comp
      ((above_tendsto r).mono_right nhdsWithin_le_nhds), ?_⟩
    filter_upwards [(above_tendsto r).eventually self_mem_nhdsWithin] with j hj
    exact (Real.toNNReal_lt_toNNReal_iff (hr.1.trans hj)).mpr hj
  refine (and_iff_right hr).trans (settled ?_)
  filter_upwards [hu.eventually (event_right (near_local h) hn hrt B y a),
    hu.eventually (Ioo_mem_nhdsGT hrt)] with j h₁ h₂
  rw [hit_iff hn h₂.2.le hy, ← near_contact hn h₂.2.le, ← near_contact hn hrt.le]
  exact h₁

/-- The prefixes with cut i. -/
def cutGate (t s : Time) (y a i : ℤ) : Set ClockField :=
  {x | ∀ᶠ q : ℕ in atTop, ((fieldWord (-q : ℤ) (2*q+2) (t-s) x).foldl
    (boxSend (-q : ℤ) (2*q+2)) (runPair y 0 a)).cut = i}

lemma cutGate_meas (t s : Time) (y a i : ℤ) : MeasurableSet (cutGate t s y a i) :=
  eventually_meas fun q => fieldWord_meas _ _ _
    (show @MeasurableSet (List Launch) ⊤
      {w | (w.foldl (boxSend (-q : ℤ) (2*q+2)) (runPair y 0 a)).cut = i} from trivial)

lemma cutGate_iff (hn : good n) (hst : s ≤ t) (hy : 1 ≤ y) (B : Bits) (a i : ℤ) :
    prefixAt s (fieldOf n B) ∈ cutGate t s y a i ↔ cut n (marks B) t s y a = i := by
  refine settled ?_
  filter_upwards [stable_race hn hst B hy a] with q hq
  rw [← hq.2]
  rfl

/-- The fields and times marked for the allowance h and the length R. -/
def lastTimes (t : Time) (y a : ℤ) (h R : ℝ) : Set (ClockField × ℝ) :=
  {p | p.2 ∈ LastAge.marked {u | (p.1,u) ∈ times t y a h} R}

lemma lastTimes_meas (t : Time) (y a : ℤ) (h R : ℝ) : MeasurableSet (lastTimes t y a h R) :=
  LastAge.marked_meas (times_meas t y a h) R

/-- A contact with none before the time r − R is marked. -/
lemma mem_lastTimes (hn : good n) (hy : 1 ≤ y) (B : Bits) (a : ℤ) {h R r : ℝ}
    (hr : r ∈ Ioo (0:ℝ) t) (hc : Contact n (marks B) t r.toNNReal y a h) {e : Time}
    (he : r - R ≤ e) (hno : ∀ s' ≤ e, ¬ Contact n (marks B) t s' y a h) :
    (fieldOf n B,r) ∈ lastTimes t y a h R := by
  refine LastAge.mem_marked ((times_iff hn hy B a h hr).2 hc) fun u hu => ?_
  have hu0 : u ∈ Ioo (0:ℝ) t := hu.1
  by_contra k
  refine hno u.toNNReal ?_ ((times_iff hn hy B a h hu0).1 hu)
  exact Real.toNNReal_le_iff_le_coe.2 ((not_le.1 k).le.trans he)

end TetrominoDeposition.Cell.ContactMarks
