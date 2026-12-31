/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.SectionBound

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorCylinder
open Graphical Shells Anchor Exchange Cuts Refill AnchorTestCount
open Shells.Variables (Scales)
universe u

namespace Exit

open LocalPrice Observe Shells.Diameter
variable {Q : Box} {k : ℕ} {i : Fin k} {n : Counts} {p : History}
  {a b : Layer} {v h d : ℝ}

def Safe (Q : Box) (n : Counts) (a b : Layer) (v h d : ℝ) :=
  ∀ p, path n a b p → p.start ∈ inner Q → p.finish ∈ inner Q →
    (∃ q, path n a b q ∧ q.start = p.start ∧ q.finish = p.finish ∧ room Q q ∧ pay p ≤ pay q) ∧
      (d < cost v p → ∃ q, path n a b q ∧ q.start = p.start ∧ q.finish = p.finish ∧
        pay p + h < pay q)

def run (a b : Layer) (j : Script) (n : Counts) := readHistory a b j (axis n)

def legal (Q : Box) (a b : Layer) (j : Script) (n : Counts) :=
  axis n ∈ readSet a b j ∧ (run a b j n).start ∈ inner Q ∧ (run a b j n).finish ∈ inner Q

def rival (a b : Layer) (j l : Script) (n : Counts) :=
  axis n ∈ readSet a b l ∧ (run a b l n).start = (run a b j n).start ∧
    (run a b l n).finish = (run a b j n).finish

def fits (Q : Box) (k : ℕ) (i : Fin k) (j : Script) (n : Counts) :=
  let p := run (entrance Q k i) (exitFace Q k i) j n
  Trace Q.d n (middle Q k i) (step Q k/2) p p (fun x _ => |(x:ℝ)-Q.b.2| ≤ Q.D*Q.W)

def check (Q : Box) (k : ℕ) (i : Fin k) (v h d : ℝ) : Set Counts :=
  let a := entrance Q k i
  let b := exitFace Q k i
  {n | ∀ j, legal Q a b j n →
    (∃ l, rival a b j l n ∧ fits Q k i l n ∧ j.2.length ≤ l.2.length) ∧
    (d < v * (time b - time a) - j.2.length →
      ∃ l, rival a b j l n ∧ (j.2.length:ℝ) + h < l.2.length)}

lemma check_meas (Q : Box) (k : ℕ) (i : Fin k) (v h d : ℝ) :
    MeasurableSet (check Q k i v h d) := by
  let a := entrance Q k i
  let b := exitFace Q k i
  have hs (j : Script) : Measurable fun n => (run a b j n).start :=
    (read_start _ _ _).comp axis_meas
  have hf (j : Script) : Measurable fun n => (run a b j n).finish :=
    (read_finish _ _ _).comp axis_meas
  have hw := (inner_finite Q).measurableSet
  have hlegal (j : Script) : MeasurableSet {n | legal Q a b j n} :=
    (axis_meas (readSet_meas a b j)).inter (((hs j) hw).inter ((hf j) hw))
  have hr (j l : Script) : MeasurableSet {n | rival a b j l n} :=
    (axis_meas (readSet_meas a b l)).inter
      ((measurableSet_eq_fun (hs l) (hs j)).inter (measurableSet_eq_fun (hf l) (hf j)))
  have hfits (j : Script) : MeasurableSet {n | fits Q k i j n} := by
    apply test_forall
    intro l
    let r := middle Q k i-step Q k/2-Q.d.T
    have ht : Measurable fun n => (run a b j n).site (look n r l) :=
      (read_site a b j (probe_read (before r) (post 0) l)).comp axis_meas
    exact test_imp (measurableSet_le (continuous_abs.measurable.comp
      ((observe_age Q.d r l).sub measurable_const)) measurable_const) (ht
        (Set.to_countable {x : ℤ | |(x:ℝ)-Q.b.2| ≤ Q.D*Q.W}).measurableSet)
  exact test_forall fun j => test_imp (hlegal j) ((test_exists fun l =>
    (hr j l).inter ((hfits l).inter (test_const _))).inter
    (test_imp (test_const _) (test_exists fun l => (hr j l).inter (test_const _))))

lemma fits_iff {j : Script} (hn : good n)
    (hp : path n (entrance Q k i) (exitFace Q k i)
      (run (entrance Q k i) (exitFace Q k i) j n)) :
    fits Q k i j n ↔ room Q (run (entrance Q k i) (exitFace Q k i) j n) := by
  unfold fits
  dsimp only
  rw [trace_iff hn hp.1 hp.1]
  unfold room History.On
  simp only [hp.2.1,hp.2.2,centered,on_piece]

lemma check_iff (hn : good n) :
    n ∈ check Q k i v h d ↔ Safe Q n (entrance Q k i) (exitFace Q k i) v h d := by
  let a := entrance Q k i
  let b := exitFace Q k i
  have hx := axis_regular hn.1
  have read (j : Script) (hj : axis n ∈ readSet a b j) :
      path n a b (run a b j n) := readHistory_valid hx hj
  have pay_eq (j : Script) : pay (run a b j n) = j.2.length := by simp [pay,run,readHistory]
  have cost_eq (j : Script) : cost v (run a b j n) = v * (time b - time a) - j.2.length := by
    rw [Refill.cost,pay_eq]
    rfl
  constructor
  · intro hc p hp hs hf
    obtain ⟨j,hj,hjp⟩ := (readHistory_iff hx).mp hp
    change run a b j n = p at hjp
    subst p
    obtain ⟨⟨l,hl,hc₁,hr⟩,hc₂⟩ := hc j ⟨hj,hs,hf⟩
    have hp' := read l hl.1
    refine ⟨⟨_,hp',hl.2.1,hl.2.2,(fits_iff hn hp').mp hc₁,?_⟩,?_⟩
    · rw [pay_eq,pay_eq]
      exact_mod_cast hr
    intro hw
    rw [cost_eq] at hw
    obtain ⟨u,hu,he⟩ := hc₂ hw
    refine ⟨_,read u hu.1,hu.2.1,hu.2.2,?_⟩
    rw [pay_eq,pay_eq]
    exact he
  · intro hs j hj
    obtain ⟨⟨p,hp,hx₁,hx₂,hroom,hge⟩,hw⟩ := hs _ (read j hj.1) hj.2.1 hj.2.2
    obtain ⟨l,hl,hlp⟩ := (readHistory_iff hx).mp hp
    change run a b l n = p at hlp
    subst p
    rw [pay_eq,pay_eq] at hge
    refine ⟨⟨l,⟨hl,hx₁,hx₂⟩,(fits_iff hn hp).mpr hroom,by exact_mod_cast hge⟩,?_⟩
    intro hh
    rw [cost_eq] at hw
    obtain ⟨q,hq,hy₁,hy₂,hy⟩ := hw hh
    obtain ⟨u,hu,huq⟩ := (readHistory_iff hx).mp hq
    change run a b u n = q at huq
    subst q
    rw [pay_eq,pay_eq] at hy
    exact ⟨u,⟨hu,hy₁,hy₂⟩,hy⟩

def bad (Q : Box) (k : ℕ) (v h d : ℝ) := ⋃ i : Fin k, (check Q k i v h d)ᶜ

lemma bad_meas (Q : Box) (k : ℕ) (v h d : ℝ) : MeasurableSet (bad Q k v h d) :=
  MeasurableSet.iUnion fun _ => (check_meas _ _ _ _ _ _).compl

lemma safe_of_mem (hn : good n) (hgood : n ∉ bad Q k v h d) (i : Fin k) :
    Safe Q n (entrance Q k i) (exitFace Q k i) v h d := by
  apply (check_iff hn).mp
  exact by_contra fun h => hgood (mem_iUnion.mpr ⟨i,h⟩)

lemma safe_of_iff {f : Counts} (he : ∀ q, path n a b q ↔ path f a b q)
    (hs : Safe Q f a b v h d) : Safe Q n a b v h d := by
  unfold Safe at *
  simp only [he]
  exact hs

lemma bad_local (hr : 0 < Q.r) (hz : Active Q.d Q.r Q.b) (hk : 2400 < k)
    {m f : Counts} (hs : Splice n m f (low Q) (high Q))
    (he : n ∈ bad Q k v h d) : f ∈ bad Q k v h d := by
  by_contra hf
  obtain ⟨i,hi⟩ := mem_iUnion.mp he
  obtain ⟨_,hr',_,ht,hw⟩ := substrip hr hz hk i
  have ha : time (entrance Q k i) = start Q k i := rfl
  have hb : time (exitFace Q k i) = start Q k i + step Q k := by
    change edge Q k i+step Q k-Q.d.T = edge Q k i-Q.d.T+step Q k
    ring
  have htop : exitFace Q k i ≤ post 0 := Bands.end_le (hb.trans_le ht)
  apply hi
  refine (check_iff hs.1).mpr (safe_of_iff (f := f) ?_ (safe_of_mem hs.2.2.1 hf i))
  intro q
  refine path_congr hs.1 hs.2.2.1 htop ?_
  intro u hl hu j
  have h₁ : start Q k i ≤ -(u:ℝ) := ha.symm.trans_le (time_order hl)
  have h₂ : -(u:ℝ) ≤ start Q k i + step Q k := (time_order hu).trans_eq hb
  rw [hs.2.2.2,ite_eq_left (hw ⟨h₁,h₂⟩)]

lemma Safe.noExit (hs : Safe Q n a b v h d) : NoExit Q n a b :=
  fun p hp hx hy => (hs p hp hx hy).1

lemma Safe.cheap (hs : Safe Q n a b v h d) {J : Bool}
    (hp : competitive Q n J a b h p) : cost v p ≤ d := by
  obtain ⟨hp,hx,hy,z,M,hz,hM,hgap⟩ := hp
  by_contra! hc
  obtain ⟨q,hq,hs',hf,he⟩ := (hs p hp hx hy).2 hc
  have hq' : z + pay q ∈ choices Q n J a b :=
    ⟨q,z,hq,hs'.symm ▸ hx,hf.symm ▸ hy,by rw [hs',hf];exact hz,rfl⟩
  linarith only [he,hgap,hM.2 hq']

end Exit
end TetrominoDeposition.Sh.AnchorCylinder
