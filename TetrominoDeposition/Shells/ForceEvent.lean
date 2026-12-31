/-
Le Chen. The events in the proof of the loss: a cheap path in one interval, a cheap path
that leaves the box, and their association. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CylRead
public import TetrominoDeposition.Shells.Selected.StayInsert
public import TetrominoDeposition.Shells.Variables.Slice
public import TetrominoDeposition.Shells.Variables.Instant

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Shells.ForceEvent

open Cell (AxisZ)
open Diameter (panel slab Region Visible ClockLaw)
open Interior (InBand)

variable {X Y : AxisZ} {a s t v l r : ℝ} {I J : Set ℤ} {p : History}

/-- One interval of duration s has a path in J of cost below l. -/
def Cheap (a s v l : ℝ) (J : Set ℤ) (X : AxisZ) : Prop :=
  ∃ p, InBand (before a) (before (a+s)) J X p ∧ p.cost v < l

/-- A path from I of cost at most r leaves J during the full interval. -/
def Leaves (a t v r : ℝ) (I J : Set ℤ) (X : AxisZ) : Prop :=
  ∃ p, slab a t X p ∧ p.start ∈ I ∧ p.cost v ≤ r ∧ ¬ p.Confined none J

lemma across_cost {c d : Layer} (h : p.Across X none c d) (v : ℝ) :
    p.cost v = v * (time d - time c) - p.reward := by
  rw [History.cost,History.duration,h.2.1,h.2.2]

lemma cheap_read (a s v l : ℝ) (J : Set ℤ) : ∃ A, Reads (Cheap a s v l J) A := by
  change Visible id (Cheap a s v l J)
  have h : Visible id (fun X => ∃ p, InBand (before a) (before (a+s)) J X p ∧
      v * (time (before (a+s)) - time (before a)) - (p.reward:ℝ) < l) :=
    Interior.cyl_visible measurable_id fun p hp =>
      Visible.of_meas (measurableSet_lt (measurable_const.sub hp.reward) measurable_const)
  refine h.congr fun X _ => exists_congr fun p => and_congr_right fun hp => ?_
  rw [across_cost hp.1]

lemma leaves_read (a t v r : ℝ) (I J : Set ℤ) : ∃ A, Reads (Leaves a t v r I J) A := by
  change Visible id (Leaves a t v r I J)
  have h : Visible id (fun X => ∃ p : History,
      p.Across X none (before a) (after (a+t)) ∧ p.start ∈ I ∧
        v * (time (after (a+t)) - time (before a)) - (p.reward:ℝ) ≤ r ∧
        ¬ Interior.Probed (before a) (after (a+t)) J X p) := by
    refine Visible.path measurable_id fun p hp =>
      (Visible.of_meas (hp.start (Set.to_countable I).measurableSet)).and
        ((Visible.of_meas (measurableSet_le (measurable_const.sub hp.reward)
          measurable_const)).and ?_)
    exact (Interior.cyl_probed measurable_id hp _ _ J).neg
  refine h.congr fun X hX => exists_congr fun p => and_congr_right fun hp =>
    and_congr_right fun _ => ?_
  rw [across_cost hp]
  exact and_congr_right fun _ => not_congr (Interior.cyl_confines_iff hX hp).symm

/-- An event that keeps its paths under an insertion is increasing in every region. -/
lemma increasing_of (cut : ∀ X, RegularAxis X → Cutting X) {E : AxisZ → Prop} {A : Set AxisZ}
    (hA : Reads E A)
    (h : ∀ X Y, Cutting X → Cutting Y → ∀ (t : ℝ) (z : Cell.Tag), (∀ u, ¬ Launch X t u) →
      (∀ s u, Launch Y s u ↔ Launch X s u ∨ (s = t ∧ u = z)) → E X → E Y)
    (D : Region) : D.Increasing A := by
  intro X Y hX hY t _ z _ hq hn hx
  exact (hA.2 Y hY).mpr (h X Y (cut X hX) (cut Y hY) t z hq hn ((hA.2 X hX).mp hx))

/-- The path after an insertion has the same sites and no larger cost. -/
lemma inserted (h : Cutting X) (h' : Cutting Y) {t : ℝ} {z : Cell.Tag}
    (hq : ∀ u, ¬ Launch X t u) (hn : ∀ s u, Launch Y s u ↔ Launch X s u ∨ (s = t ∧ u = z))
    {c d : Layer} (hp : p.Across X none c d) (v : ℝ) (J : Set ℤ) :
    ∃ q : History, q.Across Y none c d ∧ q.start = p.start ∧ q.cost v ≤ p.cost v ∧
      (q.Confined none J ↔ p.Confined none J) := by
  obtain ⟨q,hq',hs,_,hr,he⟩ := Selected.stay_insert h h' hq hn hp
  refine ⟨q,hq',hs,?_,?_⟩
  · rw [across_cost hq',across_cost hp]
    exact sub_le_sub_left (Int.cast_le.mpr hr) _
  · refine forall_congr' fun e => ?_
    rw [History.On,History.On,hq'.2.1,hq'.2.2,hp.2.1,hp.2.2]
    exact forall_congr' fun hm => by rw [he e hm.1 hm.2]

lemma cheap_increasing (cut : ∀ X, RegularAxis X → Cutting X) {A : Set AxisZ}
    (hA : Reads (Cheap a s v l J) A) (D : Region) : D.Increasing A := by
  refine increasing_of cut hA (fun X Y h h' t z hq hn => ?_) D
  rintro ⟨p,⟨hp,hc⟩,hl⟩
  obtain ⟨q,h1,_,h3,h4⟩ := inserted h h' hq hn hp v J
  exact ⟨q,⟨h1,h4.mpr hc⟩,h3.trans_lt hl⟩

lemma leaves_increasing (cut : ∀ X, RegularAxis X → Cutting X) {A : Set AxisZ}
    (hA : Reads (Leaves a t v r I J) A) (D : Region) : D.Increasing A := by
  refine increasing_of cut hA (fun X Y h h' t z hq hn => ?_) D
  rintro ⟨p,hp,hi,hl,hc⟩
  obtain ⟨q,h1,h2,h3,h4⟩ := inserted h h' hq hn hp v J
  exact ⟨q,h1,h2 ▸ hi,h3.trans hl,fun hh => hc (h4.mp hh)⟩

/-- The event of one interval is read in any region containing its box. -/
lemma cheap_local {D : Region} (h1 : D.lo ≤ a) (h2 : a+s ≤ D.hi) (h3 : J ⊆ D.sites)
    {A : Set AxisZ} (hA : Reads (Cheap a s v l J) A) : D.Local (fun X => X ∈ A) := by
  have key : ∀ X Y, (∀ t ∈ Icc D.lo D.hi, ∀ z : Cell.Tag, z.1 ∈ D.sites →
      (Launch X t z ↔ Launch Y t z)) → Cheap a s v l J X → Cheap a s v l J Y := by
    rintro X Y he ⟨p,⟨hp,hc⟩,hl⟩
    refine ⟨p,⟨Interior.cyl_persist hp hc fun t ht z hz => ?_,hc⟩,hl⟩
    exact he t ⟨h1.trans ht.1,ht.2.trans h2⟩ z (h3 hz)
  intro X Y hX hY he
  refine propext ((hA.2 X hX).trans (Iff.trans ⟨key X Y he,key Y X ?_⟩ (hA.2 Y hY).symm))
  exact fun t ht z hz => (he t ht z hz).symm

/-- L:tt-association for the complements of finitely many local increasing
events and one increasing event that reads any clocks. -/
lemma together {μ : Measure AxisZ} [IsProbabilityMeasure μ] (law : ClockLaw μ) {D : Region}
    (hD : D.lo < D.hi) (hf : D.sites.Finite) {G : Set AxisZ} (mG : MeasurableSet G)
    (iG : D.Increasing G) {E : ℕ → Set AxisZ} {c : ℝ} (hc : 0 ≤ c) (n : ℕ)
    (h : ∀ j < n, MeasurableSet (E j) ∧ D.Local (fun X => X ∈ E j) ∧ D.Increasing (E j) ∧
      c ≤ μ.real (E j)ᶜ) :
    ∃ U, MeasurableSet U ∧ G ⊆ U ∧ (∀ j < n, E j ⊆ U) ∧ D.Increasing U ∧
      μ.real Gᶜ * c^n ≤ μ.real Uᶜ := by
  induction n with
  | zero => exact ⟨G,mG,subset_rfl,by simp,iG,by simp⟩
  | succ n ih =>
    obtain ⟨U,mU,hG,hE,iU,hU⟩ := ih fun j hj => h j (hj.trans (Nat.lt_succ_self n))
    obtain ⟨mE,lE,iE,hE'⟩ := h n (Nat.lt_succ_self n)
    refine ⟨U ∪ E n,mU.union mE,hG.trans subset_union_left,?_,?_,?_⟩
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact (hE j hj).trans subset_union_left
      · exact subset_union_right
    · intro X Y hX hY t ht z hz hq hn hx
      exact hx.imp (iU X Y hX hY t ht z hz hq hn) (iE X Y hX hY t ht z hz hq hn)
    · have ha := law.association D hD hf (E n) U mE mU lE iE iU
      have h1 := measureReal_union_add_inter (μ := μ) (s := U) (t := E n) mE
      rw [inter_comm] at h1
      have h2 := probReal_compl_eq_one_sub (μ := μ) mU
      have h3 := probReal_compl_eq_one_sub (μ := μ) mE
      have h4 := probReal_compl_eq_one_sub (μ := μ) (mU.union mE)
      have h5 : μ.real Uᶜ * μ.real (E n)ᶜ ≤ μ.real (U ∪ E n)ᶜ := by
        rw [h2,h3,h4]; nlinarith
      calc μ.real Gᶜ * c^(n+1) = μ.real Gᶜ * c^n * c := by rw [pow_succ,mul_assoc]
        _ ≤ μ.real Uᶜ * μ.real (E n)ᶜ :=
          mul_le_mul hU hE' hc measureReal_nonneg
        _ ≤ _ := h5

lemma restrict_self (p : History) (c : Layer) (v : ℝ) : (p.restrict c c).cost v = 0 := by
  have h : p.steps.filter (fun d => decide (c < d.post ∧ d.post ≤ c)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro d _
    simp only [decide_eq_true_eq,not_and,not_le]
    exact id
  simp only [History.cost,History.duration,History.reward,History.restrict,h]
  simp

/-- With no cheap piece in the box, the costs of the m pieces add up. The last
instant costs at least -2. -/
lemma total (cut : Cutting X) (hs : 0 ≤ s) (m : ℕ) (hp : slab a (m*s) X p)
    (hc : p.Confined none J) (h : ∀ j < m, ¬ Cheap (a+j*s) s v l J X) :
    m*l - 2 ≤ p.cost v := by
  have on (j : ℕ) (hj : j ≤ m) : p.On none (before (a+j*s)) := by
    have h1 : (j:ℝ)*s ≤ m*s := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hs
    have h2 : 0 ≤ (j:ℝ)*s := by positivity
    refine ⟨.inl rfl,?_,?_⟩
    · rw [hp.2.1]
      exact Prod.Lex.toLex_mono (Prod.mk_le_mk.mpr ⟨by linarith,le_rfl⟩)
    · rw [hp.2.2]
      exact Prod.Lex.toLex_mono (Prod.mk_le_mk.mpr ⟨by linarith,Fin.zero_le _⟩)
  have key (j : ℕ) (hj : j ≤ m) : j*l ≤ (p.restrict p.first (before (a+j*s))).cost v := by
    induction j with
    | zero =>
      have : before (a+(0:ℕ)*s) = p.first := by rw [hp.2.1]; simp
      rw [this,restrict_self]; simp
    | succ j ih =>
      have hj' : j < m := hj
      have h1 := on j hj'.le
      have h2 := on (j+1) hj
      have hle : before (a+j*s) ≤ before (a+(j+1:ℕ)*s) :=
        Prod.Lex.toLex_mono (Prod.mk_le_mk.mpr ⟨by push_cast; linarith,le_rfl⟩)
      have e1 := Variables.cost_three cut hp.1 h1 h2 hle v
      have e2 := Variables.cost_split cut hp.1 h2 v
      have h3 : l ≤ (p.restrict (before (a+j*s)) (before (a+(j+1:ℕ)*s))).cost v := by
        by_contra hlt
        refine h j hj' ⟨_,⟨?_,?_⟩,not_le.mp hlt⟩
        · have := (Variables.cut_endpoints cut hp.1 h1 h2 hle).1
          rw [show a+(j+1:ℕ)*s = a+j*s+s by push_cast; ring] at this ⊢
          exact this
        · exact Interior.cyl_restrict cut hp.1 hc h1.1 h2.1 ⟨h1.2.1,hle,h2.2.2⟩
      have := ih hj'.le
      push_cast at *
      linarith
  have hm := on m le_rfl
  have e := Variables.cost_split cut hp.1 hm v
  have hv := (Variables.cut_endpoints cut hp.1 hm ⟨hp.1.2.1,hp.1.2.2.1,le_rfl⟩ hm.2.2).1
  have hi := (Variables.instant hv.1 (by rw [hv.2.1,hv.2.2,hp.2.2]; rfl) v).2
  linarith [key m le_rfl,(abs_le.mp hi).1]

end TetrominoDeposition.Shells.ForceEvent
