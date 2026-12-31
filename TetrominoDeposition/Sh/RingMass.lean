/-
Le Chen. T:sh-order: the exact mass of one extra ring in a prescribed
gap of a component, and the gain in one time window. Book, Chapter 20 and the ordered lists of
L:jar-spacing (Chapter 13). The proof follows Cell.spacingMass, with one extra ring.
-/
module
public import TetrominoDeposition.Sh.RingRecord

@[expose] public section
noncomputable section
set_option autoImplicit false

open Function Set MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Sh.RingTurn

open Graphical Cell MoveSearch
open Cell.Competition (Race Letter Launch Label opposite rows keepOrdinary keep_add liftWord
  lift_keep GapTag GapTag.chosen GapTag.Labels GapTag.part GapTag.inside decode windowWord
  wordMass listFactor marksProduct markWeight marks_append marks_cons outsidePart withinPart
  eraseSite lastLabel last_decode mask mask_last inside_decode outside_decode forget_reserved
  inner_law compare_union read_three takePart)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {d : ℤ} {L : ℕ} [NeZero L] {s t T : Time}
  {U W X R S A D V : List (Label L)} {J : GapTag} {y : ℤ} {v b : ℝ} {r m : ℕ}

/-- The price of one extra ring in a gap of a list of length m. -/
def oneShare (α : unitInterval) (h : Time) (m : ℕ) : ℝ :=
  Real.exp (-(h:ℝ)) * h * α / ((m:ℝ)+1)

omit [NeZero L] in
lemma list_insert (α : unitInterval) (h : Time) (A D : List (Label L)) (i : ZMod L) :
    listFactor α h (A ++ (i,true)::D) =
      (h:ℝ) * α / (((A.length+D.length:ℕ):ℝ)+1) * listFactor α h (A ++ D) := by
  simp only [listFactor,marks_append,marks_cons,markWeight,ite_true,List.length_append,
    List.length_cons,← Nat.add_assoc,Nat.factorial_succ,pow_succ]
  push_cast
  have hf : ((A.length+D.length).factorial:ℝ) ≠ 0 := by positivity
  field_simp

lemma one_mass (g : MarkedClocks α P N B) (d : ℤ) (L : ℕ) [NeZero L] (hst : s ≤ t) (htT : t ≤ T)
    (p : ZMod L → Bool) (i : ZMod L) (hp : p i = true) (U W A D V : List (Label L))
    (ha : ∀ z ∈ A ++ D, p z.1 = true ∧ z.1 ≠ i) (hv : ∀ z ∈ V, p z.1 = false) :
    let R := fun a b ω => windowWord d L (N ω) (B ω) a b
    let keep := fun ω => R t T ω = U ∧ R 0 s ω = W ∧ outsidePart p (R s t ω) = V
    let X := fun ω => withinPart p (R s t ω)
    P.real {ω | keep ω ∧ X ω = A ++ (i,true)::D} =
      oneShare α (t-s) (A.length + D.length) *
        P.real {ω | keep ω ∧ eraseSite i (X ω) = A ++ D} := by
  intro R keep X
  let : MeasurableSpace (List (Label L)) := ⊤
  let : MeasurableSingletonClass (List (Label L)) := ⟨fun _ => trivial⟩
  obtain ⟨mu,mv,mw,hl⟩ := (windowWords d L s t T hst htT).2 α _ P N B g
  let C := {ω | R t T ω = U ∧ R 0 s ω = W}
  have hc : MeasurableSet C := (mu (measurableSet_singleton U)).inter
    (mw (measurableSet_singleton W))
  have hx : Measurable X := (measurable_of_countable (withinPart p)).comp mv
  have hk : MeasurableSet {ω | ω ∈ C ∧ outsidePart p (R s t ω) = V} :=
    hc.inter (mv (Set.to_countable {Z | outsidePart p Z = V}).measurableSet)
  let c := wordMass α (T-t) U * wordMass α s W
  have hf : ∀ Z, P.real {ω | ω ∈ C ∧ R s t ω = Z} = c * wordMass α (t-s) Z := by
    intro Z
    have he : {ω | ω ∈ C ∧ R s t ω = Z} =
        {ω | R t T ω = U ∧ R s t ω = Z ∧ R 0 s ω = W} := by
      ext ω
      exact and_assoc.trans (and_congr Iff.rfl and_comm)
    rw [he,hl]
    unfold c
    ring
  have hi := inner_law α (t-s) c p hc (F:=R s t)
    (fun Z => mv (measurableSet_singleton Z)) hv hf
  have h₁ : Real.exp (-((t-s:Time):ℝ)) * P.real {ω | (ω ∈ C ∧ outsidePart p (R s t ω) = V) ∧
      eraseSite i (X ω) = A ++ D} = _ := forget_reserved g hk hx hp ha hi
  have h₂ := hi (A ++ (i,true)::D) (by
    intro z hz
    rcases List.mem_append.mp hz with hz|hz
    · exact (ha _ (List.mem_append_left _ hz)).1
    rcases List.mem_cons.mp hz with rfl|hz
    · exact hp
    exact (ha _ (List.mem_append_right _ hz)).1)
  rw [list_insert] at h₂
  have key : P.real {ω | (ω ∈ C ∧ outsidePart p (R s t ω) = V) ∧ X ω = A ++ (i,true)::D} =
      oneShare α (t-s) (A.length + D.length) *
        P.real {ω | (ω ∈ C ∧ outsidePart p (R s t ω) = V) ∧ eraseSite i (X ω) = A ++ D} := by
    refine h₂.trans ?_
    unfold oneShare
    rw [mul_left_comm,← h₁]
    ring
  simpa only [keep,C,Set.mem_ofPred_eq,and_assoc] using key

lemma share_nonneg (α : unitInterval) (h : Time) (m : ℕ) : 0 ≤ oneShare α h m :=
  div_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le h.2) α.2.1) (by positivity)

lemma share_antitone (α : unitInterval) (h : Time) : Antitone (oneShare α h) := by
  intro a b hab
  have e : (a:ℝ) ≤ b := by exact_mod_cast hab
  exact div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (Real.exp_pos _).le h.2) α.2.1)
    (by positivity) (by linarith)

/-- The record with one extra ring, in the whole window. -/
def paidRecord (J : GapTag) (U X W : List Launch) : Prop := U = J.U ∧ W = J.W ∧ oneMore J X

lemma label_insert (h : J.Labels d U W A D V)
    (g : (R = U ∧ S = W ∧ outsidePart (mask d J.part) X = V) ∧
      withinPart (mask d J.part) X = A ++ (lastLabel L,true)::D) :
    paidRecord J (R.map (decode d)) (X.map (decode d)) (S.map (decode d)) := by
  obtain ⟨⟨rfl,rfl,hv⟩,he⟩ := g
  refine ⟨h.before,h.after,?_,?_⟩
  · rw [← inside_decode,he,List.map_append,h.front,List.map_cons,h.back,last_decode]
  · have eq := outside_decode X d J.part
    rw [hv,h.outside] at eq
    simpa only [lift_keep] using congrArg keepOrdinary eq.symm

lemma record_share (g : MarkedClocks α P N B) (d : ℤ) (L : ℕ) [NeZero L]
    (hst : s ≤ t) (htT : t ≤ T) (hl : J.inside.length ≤ m) :
    let R := fun a b ω => (windowWord d L (N ω) (B ω) a b).map (decode d)
    oneShare α (t-s) m * P.real {ω | J.chosen (R t T ω) (R s t ω) (R 0 s ω)} ≤
      P.real {ω | paidRecord J (R t T ω) (R s t ω) (R 0 s ω)} := by
  intro R
  let E := {ω | J.chosen (R t T ω) (R s t ω) (R 0 s ω)}
  rcases E.eq_empty_or_nonempty with he|⟨ω,hω⟩
  · rw [show {ω | J.chosen (R t T ω) (R s t ω) (R 0 s ω)} = ∅ from he,
      measureReal_empty,mul_zero]
    exact measureReal_nonneg
  obtain ⟨A,D,V,ha⟩ := GapTag.chosen.labels (J:=J)
    (d:=d) (U:=windowWord d L (N ω) (B ω) t T) (W:=windowWord d L (N ω) (B ω) 0 s)
    (X:=windowWord d L (N ω) (B ω) s t) hω
  have eq := one_mass g d L hst htT (mask d J.part) (lastLabel L)
    (mask_last _ _) (windowWord d L (N ω) (B ω) t T)
    (windowWord d L (N ω) (B ω) 0 s) A D V ha.good ha.far
  refine le_trans ?_ (eq.symm.le.trans (measureReal_mono ?_))
  · exact mul_le_mul (share_antitone _ _ (ha.length.trans_le hl))
      (measureReal_mono fun _ h => ha.choose h) measureReal_nonneg (share_nonneg _ _ _)
  · exact fun _ h => label_insert ha h

/-! ### All records in one window -/

abbrev Records (y : ℤ) (v b : ℝ) (r m : ℕ) := {J : GapTag // fits J y v b r m}

omit [MeasurableSpace Ω] in
lemma window_cover (hy : 1 ≤ y) (v b : ℝ) (r m : ℕ) (U X W : Ω → List Launch) :
    {ω | priceWindow y v b (keepOrdinary (U ω ++ X ω ++ W ω)) ∧
        shortJoin y v r m (U ω) (X ω) (W ω)} =
      ⋃ J : Records y v b r m, {ω | J.val.chosen (U ω) (X ω) (W ω)} := by
  ext ω
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨hr,ht⟩
    rw [keep_add,keep_add] at hr
    obtain ⟨J,g,hu,hw,h⟩ := record_cover hy hr ht
    exact ⟨⟨J,g⟩,hu,hw,h⟩
  · rintro ⟨J,hu,hw,h⟩
    change priceWindow y v b _ ∧ shortJoin y v r m _ _ _
    rw [hu,hw,keep_add,keep_add]
    exact record_event h hy J.property

lemma window_gain (h : MarkedClocks α P N B) (hst : s ≤ t) (htT : t ≤ T)
    (d : ℤ) (L : ℕ) [NeZero L] (hy : 1 ≤ y) (hv : 0 ≤ v) (b : ℝ) (r m : ℕ)
    (hd : d + 1 + r ≤ 0) (hd' : (r:ℤ) + 2 ≤ d+L) :
    let R := fun a b ω => (windowWord d L (N ω) (B ω) a b).map (decode d)
    let X := fun ω => R t T ω ++ R s t ω ++ R 0 s ω
    let E := {ω | priceWindow y v b (keepOrdinary (X ω)) ∧
      shortJoin y v r m (R t T ω) (R s t ω) (R 0 s ω)}
    let G := {ω | halfGain d L y v b (X ω)}
    oneShare α (t-s) m * P.real E ≤ P.real (E ∩ G) := by
  intro R X E G
  have hm : MeasurableSet G :=
    read_three h d L hst htT (fun U V W => halfGain d L y v b (U ++ V ++ W))
  have e : E = ⋃ J : Records y v b r m,
      {ω | J.val.chosen (R t T ω) (R s t ω) (R 0 s ω)} :=
    window_cover hy v b r m _ _ _
  rw [e]
  have hf (J : Records y v b r m) := read_three h d L hst htT J.val.chosen
  refine compare_union _ _ hf hm ?_ (share_nonneg _ _ _) ?_
  · intro J K ne
    apply Set.disjoint_left.mpr
    rintro ω ⟨hu,hw,hj⟩ ⟨hu',hw',hk⟩
    exact ne (Subtype.ext (record_unique hj hk hy J.property K.property
      (hu.symm.trans hu') (hw.symm.trans hw')))
  · intro J
    refine (record_share h d L hst htT J.property.1).trans (measureReal_mono ?_)
    rintro ω ⟨hu,hw,hx⟩
    refine ⟨⟨hu,hw,more_hit hx⟩,?_⟩
    have hu : R t T ω = J.val.U := hu
    have hw : R 0 s ω = J.val.W := hw
    change halfGain d L y v b (R t T ω ++ R s t ω ++ R 0 s ω)
    rw [hu,hw]
    exact more_gain hx hy hv J.property hd hd'

end TetrominoDeposition.Sh.RingTurn
