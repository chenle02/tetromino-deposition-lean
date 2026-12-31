/-
Le Chen. IV.3. Book, Chapter 20. Adapted for upright payment from Shells/Diameter
(Threshold, Exterior, InsertGain, SeeLeads, SeeBridge).
-/
module

public import TetrominoDeposition.Shells.Diameter.Proof
public import TetrominoDeposition.Sh.UprightDiameter.Splice
public import TetrominoDeposition.Sh.UprightDiameter.Readers
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Priced.Core

open Shells
open Cell (AxisZ)
open Variables (Scales)
open Diameter hiding Hits WideAt Wide Ordinary Gain ConfinedGain Bins Uniform

section

/-- Avoidance is required throughout the comparison box on both
layers, including both deterministic faces. -/
def Avoids (U : Region) (p : History) : Prop :=
  ∀ c, IsLayer none c → c ∈ Icc (before U.lo) (after U.hi) → p.site c ∉ U.sites

/-- Rivals consist of the floor, if any, and all avoiding scores.
Using individual comparisons also handles missing classes. -/
def Clears (a T : ℝ) (f : Price) (U : Region) (floor : Option ℝ)
    (X : AxisZ) (s : ℝ) : Prop :=
  (∀ y, floor = some y → y ≤ s) ∧
  ∀ p z, Offered (slab a T X) f p z → Avoids U p → z ≤ s

/-- The piecewise linear test of the box, thresholded at one. -/
def Leads (a T : ℝ) (f : Price) (U : Region) (floor : Option ℝ)
    (b : ℝ) (X : AxisZ) : Prop :=
  ∃ p s, Offered (slab a T X) f p s ∧ Clears a T f U floor X (s-b)

/-- A prefix and suffix with one common price yield a high enough
score if the required gain can be inserted. No hypothesis of an
actual connection enters this exterior test. -/
def Bridge (a T : ℝ) (f : Price) (U : Region) (floor : Option ℝ)
    (b u t : ℝ) (I : Set ℤ) (gain : ℝ) (X : AxisZ) : Prop :=
  ∃ p q : History, p.Across X none (before a) (before u) ∧
    q.Across X none (before (u+t)) (after (a+T)) ∧
    p.finish ∈ I ∧ q.start ∈ I ∧ ∃ r, f p.start q.finish r ∧
      Clears a T f U floor X (r + pay p + gain + pay q - b)

end

section

variable {X Y : AxisZ} {S : Scales} {U : Region} {I : Set ℤ} {f : Price}
  {a T b z t u s d v A H D : ℝ} {floor : Option ℝ} {p q : History}

lemma Clears.mono (h : Clears a T f U floor X s) (hs : s ≤ d) :
    Clears a T f U floor X d :=
  ⟨fun _ hy => (h.1 _ hy).trans hs,fun p r hp hu => (h.2 p r hp hu).trans hs⟩

lemma Clears.persist {j : ℝ} {w : Cell.Tag}
    (h : Clears a T f U floor X s)
    (hj : j ∈ Icc U.lo U.hi) (hw : w.1 ∈ U.sites)
    (hnew : ∀ r z, Launch Y r z ↔ Launch X r z ∨ (r = j ∧ z = w)) :
    Clears a T f U floor Y s := by
  refine ⟨h.1,?_⟩
  rintro p x ⟨hp,hx⟩ hu
  refine h.2 p x ⟨splice_persist hp ?_,hx⟩ hu
  intro r _ _ e
  rw [hnew]
  refine ⟨fun h => h.resolve_right ?_,Or.inl⟩
  rintro ⟨rfl,rfl⟩
  apply hu (before r) (Or.inl rfl) _ hw
  constructor
  · rcases hj.1.eq_or_lt with he|he
    · rw [he]
    · exact (show before U.lo < before r from Prod.Lex.lt_iff.mpr (.inl he)).le
  · rcases hj.2.eq_or_lt with he|he
    · rw [he]
      exact Prod.Lex.le_iff.mpr (.inr ⟨rfl,show (0:Fin 3) ≤ 2 by decide⟩)
    · exact (show before r < after U.hi from Prod.Lex.lt_iff.mpr (.inl he)).le

lemma Bridge.persist {j : ℝ} {w : Cell.Tag}
    (h : Bridge a T f U floor b u t I s X)
    (hj : j ∈ Icc U.lo U.hi) (hw : w.1 ∈ U.sites)
    (hr : j ∈ Ioo u (u+t))
    (hnew : ∀ r z, Launch Y r z ↔ Launch X r z ∨ (r = j ∧ z = w)) :
    Bridge a T f U floor b u t I s Y := by
  obtain ⟨p,q,hp,hq,hi,hj',r,hf,hc⟩ := h
  refine ⟨p,q,splice_unaffected hnew hp ?_,splice_unaffected hnew hq ?_,
    hi,hj',r,hf,hc.persist hj hw hnew⟩
  · exact fun _ h => ((show before u < after j from Prod.Lex.lt_iff.mpr (.inl hr.1)).not_ge h).elim
  · exact fun h => ((show before j < before (u+t) from
      Prod.Lex.lt_iff.mpr (.inl hr.2)).not_ge h).elim

end

section

variable {X Y : AxisZ} {S : Scales} {U : Region} {I : Set ℤ} {f : Price}
  {a T b z t u s d v A H D : ℝ} {floor : Option ℝ} {p q : History}

lemma Bridge.leads (cut : Cutting X)
    (h : Bridge a T f U floor b u t (siteWindow z (A*S.W t)) (v*t+H*S.B t) X)
    (he : Gain S v u t z A H D X) :
    Leads a T f U floor b X := by
  obtain ⟨p,q,hp,hq,hi,hj,r,hf,hc⟩ := h
  obtain ⟨k,hk,hl,hr,_,hk'⟩ := he _ hi _ hj
  obtain ⟨w,hw,hs,he',hw'⟩ := splice_join cut hp hk hq hl.symm hr
  refine ⟨w,r+pay w,⟨hw,r,by rwa [hs,he'],rfl⟩,hc.mono ?_⟩
  rw [cost,panel_duration_gain hk] at hk'
  rw [hw']
  linarith only [hk']

lemma Leads.persist {j : ℝ} {w : Cell.Tag}
    (h : Leads a T f U floor b X)
    (cut : Cutting X) (cut' : Cutting Y)
    (hj : j ∈ Icc U.lo U.hi) (hw : w.1 ∈ U.sites)
    (hquiet : ∀ e, ¬ Launch X j e)
    (hnew : ∀ r z, Launch Y r z ↔ Launch X r z ∨ (r = j ∧ z = w)) :
    Leads a T f U floor b Y := by
  obtain ⟨p,s,hp,hc⟩ := h
  obtain ⟨q,r,hq,hr⟩ := splice_offer cut cut' hquiet hnew hp
  exact ⟨q,r,hq,(hc.persist hj hw hnew).mono (sub_le_sub hr le_rfl)⟩

end

section

variable {U : Region} {a T b w u t z : ℝ} {m : ℕ} {l : Layout m} {r : Fin m → ℝ}
  {s : AxisZ → ℝ} {floor : Option ℝ} {I : Set ℤ}

def misses (U : Region) (X : AxisZ) (p : History) : Prop :=
  ∀ j, let c := probe (before U.lo) (after U.hi) j X
       c ∈ Icc (before U.lo) (after U.hi) → p.site c ∉ U.sites

lemma misses_iff {X : AxisZ} {p : History} (hX : RegularAxis X) (hp : p.Valid X none) :
    misses U X p ↔ Avoids U p := by
  constructor
  · intro h c _ hc hs
    obtain ⟨j,_,h₁,h₂,he,_⟩ := probe_pair hX hp hp (.inl rfl) hc.1 (after U.hi)
    exact h j ⟨h₁,h₂.trans hc.2⟩ (he.symm ▸ hs)
  · intro h j
    exact h _ (probe_isLayer (.inl rfl) (.inr (.inl rfl)) j X)

lemma Sight.misses_event {p : AxisZ → History} (hp : ReadPay id p) :
    Visible id (fun X => misses U X (p X)) := by
  refine Visible.all fun j => Visible.imp (Visible.of_meas ?_) (Visible.neg (Visible.of_meas ?_))
  · exact (probe_read _ _ j).inside _ _
  · exact (Set.to_countable U.sites).measurableSet.preimage (hp.site _ (probe_read _ _ j))

lemma Sight.level (hs : Measurable s) :
    Visible id (fun X => ∀ y, floor = some y → y ≤ s X) := by
  cases floor with
  | none =>
    simp only [reduceCtorEq,IsEmpty.forall_iff,forall_const]
    exact Visible.const _
  | some y =>
    simp only [Option.some.injEq,forall_eq']
    exact Visible.of_meas (measurableSet_le measurable_const hs)

lemma Sight.clears (hs : Measurable s) :
    Visible id (fun X => Clears a T (l.price r) U floor X (s X)) := by
  refine (Sight.level hs).and ?_
  have H : Visible id (fun X => ∃ p z, Offered (slab a T X) (l.price r) p z ∧
      misses U X p ∧ s X < z) :=
    Sight.score measurable_id measurable_const fun p z hp hz =>
      (Sight.misses_event hp).and (Visible.of_meas (measurableSet_lt hs hz))
  refine H.neg.congr fun X hX => ⟨?_,?_⟩
  · intro h p z hp hu
    exact le_of_not_gt fun hz => h ⟨p,z,hp,(misses_iff hX hp.1.1).mpr hu,hz⟩
  · rintro h ⟨p,z,hp,hu,hz⟩
    exact hz.not_ge (h p z hp ((misses_iff hX hp.1.1).mp hu))

lemma sees_leads : ∃ A, Reads (Leads a T (l.price r) U floor b) A := by
  have h : Visible id (Leads a T (l.price r) U floor b) :=
    Sight.score measurable_id measurable_const fun _ _ _ hs =>
      Sight.clears (hs.sub measurable_const)
  exact h

end

section

variable {U : Region} {a T b w u t z : ℝ} {m : ℕ} {l : Layout m} {r : Fin m → ℝ}
  {s : AxisZ → ℝ} {floor : Option ℝ} {I : Set ℤ}

lemma sees_bridge : ∃ A, Reads (Bridge a T (l.price r) U floor b u t I z) A := by
  have H : Visible id (fun X =>
      ∃ p : History, p.Across X none (before a) (before u) ∧
      ∃ q : History, q.Across X none (before (u+t)) (after (a+T)) ∧
        p.finish ∈ I ∧ q.start ∈ I ∧ ∃ i, l.admits i p.start q.finish ∧
        Clears a T (l.price r) U floor X (r i + pay p + z + pay q - b)) := by
    refine Sight.path measurable_id fun p hp => Sight.path measurable_id fun q hq =>
      Visible.and (Visible.of_meas ((Set.to_countable I).measurableSet.preimage hp.finish))
      (Visible.and (Visible.of_meas ((Set.to_countable I).measurableSet.preimage hq.start)) ?_)
    refine Visible.ex fun i => (Visible.admits i hp.start hq.finish).and (Sight.clears ?_)
    exact (((measurable_const.add hp.reward).add measurable_const).add hq.reward).sub
      measurable_const
  suffices Visible id (Bridge a T (l.price r) U floor b u t I z) from this
  refine H.congr fun X _ => ⟨?_,?_⟩
  · rintro ⟨p,hp,q,hq,hi,hj,i,he,h⟩
    exact ⟨p,q,hp,hq,hi,hj,r i,Layout.price_iff.mpr ⟨i,he,rfl⟩,h⟩
  · rintro ⟨p,q,hp,hq,hi,hj,y,he,h⟩
    obtain ⟨i,hi',rfl⟩ := Layout.price_iff.mp he
    exact ⟨p,hp,q,hq,hi,hj,i,hi',h⟩

end

end TetrominoDeposition.Sh.Upright.Priced.Core
