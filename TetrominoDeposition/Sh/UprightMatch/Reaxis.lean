/-
Le Chen. T:sh-order, I14b, I14c. A system may be given any axis which
shows the same launches between its two ends. Admissibility, the runs, the
arrivals and the continuations stay the same.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Exchange.WindowsReads

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Cell (AxisZ Tag)
open Shells Exchange

variable {s t : System} {X Y : AxisZ} {o : ZeroOption} {J : Bool} {p : History} {a b : Layer}

/-- The system s with the axis X. -/
def onAxis (s : System) (X : AxisZ) : System := {s with axis := X}

/-- Between the two ends the axes X and Y show the same launches. -/
def Alike (s : System) (X Y : AxisZ) : Prop :=
  ∀ (t : ℝ) (z : Tag), -s.cut.1 ≤ t → t < s.rest → (Launch X t z ↔ Launch Y t z)

lemma Alike.symm (h : Alike s X Y) : Alike s Y X := fun t z h1 h2 => (h t z h1 h2).symm

lemma Alike.across (h : Alike s X Y) (ha : before (-s.cut.1) ≤ a) (hb : b ≤ before s.rest)
    (hp : p.Across X o a b) : p.Across Y o a b := by
  refine ⟨Exchange.Windows.transfer hp.1 hp.1.1 hp.1.2.1 ?_,hp.2⟩
  intro c d z hc hd
  have h1 : before (-s.cut.1) ≤ c := ha.trans (hp.2.1.symm.trans_le hc)
  have h2 : d ≤ before s.rest := (hd.trans_eq hp.2.2).trans hb
  unfold Required
  refine or_congr ?_ Iff.rfl
  constructor
  · rintro ⟨r,e,hL,rfl,rfl,rfl⟩
    exact ⟨r,e,(h _ _ (Exchange.Windows.before_iff.mp h1)
      (Exchange.Windows.after_before.mp h2)).mp hL,rfl,rfl,rfl⟩
  · rintro ⟨r,e,hL,rfl,rfl,rfl⟩
    exact ⟨r,e,(h _ _ (Exchange.Windows.before_iff.mp h1)
      (Exchange.Windows.after_before.mp h2)).mpr hL,rfl,rfl,rfl⟩

variable (hX : Alike s X s.axis)
include hX

lemma onAxis_runs {c : ℝ} : (onAxis s X).Runs o J p c ↔ s.Runs o J p c :=
  and_congr ⟨hX.across le_rfl le_rfl,hX.symm.across le_rfl le_rfl⟩ Iff.rfl

lemma onAxis_admissible (h : Windows.Admissible s) : Windows.Admissible (onAxis s X) where
  time := h.time
  good := h.good
  marks := h.marks
  ordered := h.ordered
  quiet := h.quiet
  reads := fun t i e h1 h2 => (hX t (i,e) h1 h2).trans (h.reads t i e h1 h2)

lemma onAxis_arrivals (hb : a ≤ before s.rest) (i : ℤ) :
    Windows.arrivals (onAxis s X) a J i = Windows.arrivals s a J i := by
  ext x
  exact ⟨fun ⟨p,c,h,r⟩ => ⟨p,c,hX.across le_rfl hb h,r⟩,
    fun ⟨p,c,h,r⟩ => ⟨p,c,hX.symm.across le_rfl hb h,r⟩⟩

lemma onAxis_continuations (ha : before (-s.cut.1) ≤ b) (i : ℤ) :
    Windows.continuations (onAxis s X) b i = Windows.continuations s b i := by
  ext x
  exact ⟨fun ⟨p,h,r⟩ => ⟨p,hX.across ha le_rfl h,r⟩,
    fun ⟨p,h,r⟩ => ⟨p,hX.symm.across ha le_rfl h,r⟩⟩

lemma onAxis_catches {V : Windows.Pair} {L : ℝ} :
    Windows.Catches V (onAxis s X) L ↔ Windows.Catches V s L :=
  forall₅_congr fun _ _ _ _ _ => imp_congr (onAxis_runs hX) Iff.rfl

omit hX in
/-- The three arrays do not see the change of the axes. -/
lemma onAxis_arrays {V : Windows.Pair} (hX : Alike s X s.axis) (hY : Alike t Y t.axis)
    (hs : Windows.Fits V s) (ht : Windows.Fits V t)
    (h : Windows.Arrays V (onAxis s X) (onAxis t Y)) : Windows.Arrays V s t := by
  obtain ⟨-,-,s1,s2,s3,s4⟩ := hs
  obtain ⟨-,-,t1,t2,t3,t4⟩ := ht
  have lt {u v : Layer} (h : time u < time v) : u ≤ v := Prod.Lex.le_iff.mpr (.inl h)
  have ab : V.a ≤ V.b := lt (s2.trans s3)
  refine ⟨fun J => ?_,?_⟩
  · obtain ⟨c,hc⟩ := h.1 J
    refine ⟨c,fun i hi => ?_⟩
    have := hc i hi
    rwa [onAxis_arrivals hX (ab.trans s4),onAxis_arrivals hY (ab.trans t4)] at this
  · obtain ⟨c,hc⟩ := h.2
    refine ⟨c,fun i hi => ?_⟩
    have := hc i hi
    rwa [onAxis_continuations hX (s1.trans ab),onAxis_continuations hY (t1.trans ab)] at this

end TetrominoDeposition.Sh.Upright.MatchPort
