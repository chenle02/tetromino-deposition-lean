/-
Le Chen. I10h IV.3, part C. The confined gain of one upright panel can be read from the
axis. It is read in its box and is increasing in the launches there. Book, Chapter 20. Adapts
Shells.GainLinks to the upright payment.
-/
module

public import TetrominoDeposition.Sh.UprightDiameter.PartsTarget
public import TetrominoDeposition.Sh.UprightExposure.Stay
public import TetrominoDeposition.Sh.UprightExposure.Read
public import TetrominoDeposition.Shells.Interior.CylRead
public import TetrominoDeposition.Shells.Interior.CylConfined
public import TetrominoDeposition.Shells.ForceEvent

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Upright.Priced

open Shells
open Cell (AxisZ)
open Diameter (Region Visible Script readHistory readSet readHistory_iff readHistory_valid)
open Interior (InBand Probed)
open Shells.Variables (Scales)

variable {X Y : AxisZ} {a t v r : ℝ} {I J : Set ℤ}

/-- Every pair of I is connected inside J at upright cost at most r. -/
def Joined (a t v r : ℝ) (I J : Set ℤ) (X : AxisZ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, ∃ p, InBand (before a) (before (a+t)) J X p ∧
    p.start = i ∧ p.finish = j ∧ cost v p ≤ r

lemma gain_joined {S : Scales} {z A H D : ℝ} :
    Gain S v a t z A H D X ↔ Joined a t v (-(H*S.B t)) (siteWindow z (A*S.W t))
      (siteWindow z (D*S.W t)) X := by
  refine forall₂_congr fun i _ => forall₂_congr fun j _ => exists_congr fun p => ?_
  unfold InBand Diameter.panel
  tauto

/-- The payment of a script does not depend on the axis. -/
lemma script_pay_read (a b : Layer) (k : Script) :
    Measurable (fun X => pay (readHistory a b k X)) := by
  simp only [pay, Bar.historyReward, readHistory, List.map_map, Function.comp_def,
    Diameter.readDecision, Bar.actionReward]
  exact measurable_const

lemma script_seen (a b : Layer) (k : Script) : Diameter.Observed id (readHistory a b k) :=
  ⟨Diameter.read_start a b k, Diameter.read_finish a b k,
    (measurable_of_countable (fun j : ℤ => (j : ℝ))).comp (Diameter.read_reward a b k),
    fun _ hc => Diameter.read_site a b k hc⟩

lemma pair_read (a t v r : ℝ) (J : Set ℤ) (i j : ℤ) :
    Visible id (fun X => ∃ p, InBand (before a) (before (a+t)) J X p ∧
      p.start = i ∧ p.finish = j ∧ cost v p ≤ r) := by
  let b := before (a+t)
  have H : Visible id (fun X => ∃ k, X ∈ readSet (before a) b k ∧
      Probed (before a) b J X (readHistory (before a) b k X) ∧
      (readHistory (before a) b k X).start = i ∧ (readHistory (before a) b k X).finish = j ∧
      v*((a+t)-a) - pay (readHistory (before a) b k X) ≤ r) := by
    refine Visible.ex fun k => (Visible.of_meas (Diameter.readSet_meas _ b k)).and ?_
    have hp := script_seen (before a) b k
    exact (Interior.cyl_probed measurable_id hp _ b J).and
      ((Visible.of_meas (measurableSet_eq_fun hp.start measurable_const)).and
        ((Visible.of_meas (measurableSet_eq_fun hp.finish measurable_const)).and
          (Visible.of_meas (measurableSet_le
            (measurable_const.sub (script_pay_read _ b k)) measurable_const))))
  refine H.congr fun X hX => ⟨?_,?_⟩
  · rintro ⟨k,hk,hb,hs,hf,hc⟩
    have hp := readHistory_valid hX hk
    refine ⟨_,⟨hp,(Interior.cyl_confines_iff hX hp).mpr hb⟩,hs,hf,?_⟩
    rw [cost,History.duration,hp.2.1,hp.2.2]
    exact hc
  · rintro ⟨p,⟨hp,hb⟩,hs,hf,hc⟩
    have hb := (Interior.cyl_confines_iff hX hp).mp hb
    rw [cost,History.duration,hp.2.1,hp.2.2] at hc
    obtain ⟨k,hk,rfl⟩ := (readHistory_iff hX).mp hp
    exact ⟨k,hk,hb,hs,hf,hc⟩

lemma joined_reads (a t v r : ℝ) (I J : Set ℤ) : ∃ E, Reads (Joined a t v r I J) E := by
  have h : Visible id (fun X => ∀ i : I, ∀ j : I, ∃ p,
      InBand (before a) (before (a+t)) J X p ∧ p.start = i ∧ p.finish = j ∧ cost v p ≤ r) :=
    Visible.all fun i => Visible.all fun j => pair_read a t v r J i j
  exact h.congr fun X _ => by simp only [Joined,Subtype.forall]

/-- An inserted launch is used as a rewarded stay, so no connection is lost. -/
lemma joined_increasing (cut : ∀ X, RegularAxis X → Cutting X) {E : Set AxisZ}
    (hE : Reads (Joined a t v r I J) E) (D : Region) : D.Increasing E := by
  refine ForceEvent.increasing_of cut hE (fun X Y h h' u z hq hn hx i hi j hj => ?_) D
  obtain ⟨p,⟨hp,hc⟩,hs,hf,hr⟩ := hx i hi j hj
  obtain ⟨q,hq',hs',hf',hpay,he⟩ := Trace.stay_insert h h' hq hn hp
  refine ⟨q,⟨hq',fun c hh => ?_⟩,hs'.trans hs,hf'.trans hf,?_⟩
  · have hm : c ∈ Icc (before a) (before (a+t)) := by
      rw [← hq'.2.1,← hq'.2.2]; exact hh.2
    rw [he c hh.1 hm]
    exact hc c ⟨hh.1,by rw [hp.2.1,hp.2.2]; exact hm⟩
  · refine le_trans ?_ hr
    rw [cost,cost,History.duration,History.duration,hq'.2.1,hq'.2.2,hp.2.1,hp.2.2]
    exact sub_le_sub_left hpay _

lemma joined_local {D : Region} (h1 : D.lo ≤ a) (h2 : a+t ≤ D.hi) (h3 : J ⊆ D.sites)
    {E : Set AxisZ} (hE : Reads (Joined a t v r I J) E) : D.Local (fun X => X ∈ E) := by
  have key : ∀ X Y, (∀ s ∈ Icc D.lo D.hi, ∀ z : Cell.Tag, z.1 ∈ D.sites →
      (Launch X s z ↔ Launch Y s z)) → Joined a t v r I J X → Joined a t v r I J Y := by
    intro X Y he hx i hi j hj
    obtain ⟨p,⟨hp,hc⟩,hh⟩ := hx i hi j hj
    refine ⟨p,⟨Interior.cyl_persist hp hc fun s hs z hz => ?_,hc⟩,hh⟩
    exact he s ⟨h1.trans hs.1,hs.2.trans h2⟩ z (h3 hz)
  intro X Y hX hY he
  refine propext ((hE.2 X hX).trans (Iff.trans ⟨key X Y he,key Y X ?_⟩ (hE.2 Y hY).symm))
  exact fun s hs z hz => (he s hs z hz).symm

end TetrominoDeposition.Sh.Upright.Priced
