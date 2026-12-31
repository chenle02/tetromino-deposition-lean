/-
Le Chen. T:sh-order, I11c. A high segment gives an increasing request in the central band.
Book, Chapter 20. Adapts Shells.Common.PathLift and BandRequest.
-/
module

public import TetrominoDeposition.Sh.UprightAddition.Replay
public import TetrominoDeposition.Shells.Common.BandRequest

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.A3

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Common (Segment)

open Insertion
open Common (ask copyBand copy_launch plant_spec blank_regular blank_quiet QuietEnds inside_open)
open Interior (Loose loose_of_across)

/-- The launch inclusion is needed only at sites occupied by the old segment.
Both endpoint decisions are retained, even for a single instantaneous stay. -/
lemma high_mono {A : Payment} {v u b W h y : ℝ} {X Y : AxisZ}
    (hx : RegularAxis X) (hy : RegularAxis Y) (hv : 0 ≤ v) (hh : 0 < h)
    (hinc : ∀ t ∈ Icc u (u+b), ∀ z : Cell.Tag, z.1 ∈ siteWindow y W →
      Launch X t z → Launch Y t z)
    (hs : ∃ p, High A v u (u+b) W h y X p) :
    ∃ p, High A v u (u+b) W h y Y p := by
  obtain ⟨p,hp⟩ := hs
  obtain ⟨q,hq,⟨l,r,hl,_,hf,he⟩,_⟩ := trim_success hv hh hp
  have ho := loose_of_across (show q.Across X none (before l) (after r) from ⟨hq.1,hf,he⟩)
  have ht : Loose Y l r q := by
    refine ⟨hf,he,ho.order,fun d hd => ?_⟩
    obtain ⟨ha,he',hs',z,hz,hi,hx'⟩ := ho.action d hd
    obtain ⟨hon,e,hr⟩ := Selected.action_before hq.1 d hd
    refine ⟨ha,he',hs',z,hz,hi,?_⟩
    rw [Selected.launch_unique hx hx' hr]
    apply hinc _ _ _ (hq.2.2.2.1 _ hon) hr
    exact ⟨Prod.Lex.monotone_fst _ _ (hq.2.1.trans hon.2.1),
      Prod.Lex.monotone_fst _ _ (hon.2.2.trans hq.2.2.1)⟩
  obtain ⟨w,hw,hsite,hr⟩ := lift_fill A ht hy hl
  have hf' : w.first = q.first := hw.2.1.trans hf.symm
  have he' : w.last = q.last := hw.2.2.trans he.symm
  refine ⟨w,hw.1,hq.2.1.trans_eq hf'.symm,he'.trans_le hq.2.2.1,?_,?_⟩
  · intro c hc
    rw [hsite]
    exact hq.2.2.2.1 c ⟨hc.1,by rw [← hf',← he']; exact hc.2⟩
  · apply hq.2.2.2.2.trans
    rw [score,score,History.duration,History.duration,hf',he']
    exact sub_le_sub (div_le_div_of_nonneg_right (Int.cast_le.mpr hr) (by norm_num)) le_rfl

variable {A : Payment} {v x u b y W : ℝ} {E : Set AxisZ} {read : Reader} {X : AxisZ}

lemma ask_increasing (hv : 0 ≤ v) (hh : 0 < x)
    (he : Reads (Reaches A v u b W x y) E) :
    ∀ d e, Proper (ask u b y W E).band d → Proper (ask u b y W E).band e →
    Extends d e → d ∈ (ask u b y W E).event → e ∈ (ask u b y W E).event := by
  intro d e hd he' hde h
  obtain ⟨hx,h₁⟩ := plant_spec (u := u) blank_regular hd (fun _ _ _ => blank_quiet _)
  obtain ⟨hy,h₂⟩ := plant_spec (u := u) blank_regular he' (fun _ _ _ => blank_quiet _)
  refine (he.2 _ hy).mpr (high_mono hx hy hv hh ?_ ((he.2 _ hx).mp h))
  intro t _ z _ ht
  rcases (h₁ t z).mp ht with hq|⟨hn,ha⟩
  · exact (blank_quiet _ _ hq).elim
  exact (h₂ t z).mpr (.inr ⟨hn,hde _ _ ha⟩)

lemma ask_exact (hr : Extraction read) (hv : 0 ≤ v) (hh : 0 < x) (hb : 0 < b)
    (he : Reads (Reaches A v u b W x y) E) (hx : RegularAxis X) (hq : QuietEnds u b X) :
    X ∈ SuccessAt read (ask u b y W E) (u,0) ↔ X ∈ E := by
  obtain ⟨hc,ht⟩ := copy_launch (u := u) (W := W) (y := y) hr hb hx
  change copyBand read u b y W X ∈ E ↔ X ∈ E
  rw [he.2 _ hc,he.2 _ hx]
  exact ⟨high_mono hc hx hv hh (fun t _ z _ h => ((ht t z).mp h).2.2),
    high_mono hx hc hv hh (fun t h z hz hl =>
      (ht t z).mpr ⟨inside_open hq h hl,hz,hl⟩)⟩

end TetrominoDeposition.Sh.A3
