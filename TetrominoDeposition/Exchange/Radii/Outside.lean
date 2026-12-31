/-
Le Chen. Two inputs that agree off the hole I_r are changed together, and their outputs
agree off I_r. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.Radii.Off
public import TetrominoDeposition.Exchange.Radii.Output

@[expose] public section
noncomputable section

open MeasureTheory Function Set

namespace TetrominoDeposition.Exchange.Radii

open Shells Shells.Variables
open Cell (AxisZ Copies Horizon Tag refill fillAt)

/-- The pair T is V with the launches N added, at times beyond the hole b of every
site and inside the hole B. -/
structure Added (b B : Horizon) (N : Bool → Set (ℝ × Tag)) (V T : Clock × Clock) : Prop where
  adds : ∀ k t j, Launch (side k T).1 t j ↔ Launch (side k V).1 t j ∨ (t,j) ∈ N k
  far : ∀ k, ∀ q ∈ N k, ∀ j, Off b q.1 j
  near : ∀ k, ∀ q ∈ N k, ¬ Off B q.1 q.2

variable {b B : Horizon} {N : Bool → Set (ℝ × Tag)} {V T V' T' : Clock × Clock}

lemma same_iff {X Y : Clock × Clock} : SameOutside b (values X) (values Y) ↔
    ∀ k t j, Off b t j → (Launch (side k X).1 t j ↔ Launch (side k Y).1 t j) := by
  have e : SameOutside b (values X) (values Y) ↔
      refill b X.1.1 0 = refill b Y.1.1 0 ∧ refill b X.2.1 0 = refill b Y.2.1 0 := Prod.ext_iff
  rw [e, refill_iff b X.1.2 Y.1.2, refill_iff b X.2.2 Y.2.2]
  exact ⟨fun h k => by cases k; exacts [h.2, h.1], fun h => ⟨h true, h false⟩⟩

/-- The big hole of V filled with T gives T. -/
lemma Added.filled (h : Added b B N V T) : fillAt B (values V) (values T) = values T := by
  have hs : SameOutside B (values V) (values T) := same_iff.2 fun k t j ho => by
    rw [h.adds]
    exact ⟨Or.inl, fun g => g.resolve_right fun hn => h.near k _ hn ho⟩
  exact Prod.ext (refill_self B (congrArg Prod.fst hs)) (refill_self B (congrArg Prod.snd hs))

/-- Equality off the small hole passes from the inputs to the changed pairs. -/
lemma Added.same (h : Added b B N V T) (h' : Added b B N V' T')
    (hs : SameOutside b (values V) (values V')) : SameOutside b (values T) (values T') :=
  same_iff.2 fun k t j ho => by rw [h.adds, h'.adds, same_iff.1 hs k t j ho]

lemma clean_iff {a a' : ℝ} {X : Clock × Clock} : Clean a a' (values X) ↔
    (∀ k t j, t = -a ∨ t = -a' → ¬ Launch (side k X).1 t j) ∧
      ∀ t i j, Launch (side true X).1 t i → ¬ Launch (side false X).1 t j := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun k t j ht => ?_, h2⟩
    cases k
    · rcases ht with rfl | rfl
      exacts [(h1 j).2.2.1, (h1 j).2.2.2]
    · rcases ht with rfl | rfl
      exacts [(h1 j).1, (h1 j).2.1]
  · rintro ⟨h1, h2⟩
    exact ⟨fun j => ⟨h1 true _ j (Or.inl rfl), h1 true _ j (Or.inr rfl),
      h1 false _ j (Or.inl rfl), h1 false _ j (Or.inr rfl)⟩, h2⟩

/-- A clash of the changed pair is seen off the small hole. -/
lemma Added.clean {a a' : ℝ} (h : Added b B N V T) (h' : Added b B N V' T')
    (hs : SameOutside b (values V) (values V')) (hV : Clean a a' (values V'))
    (hT : Clean a a' (values T)) : Clean a a' (values T') := by
  rw [clean_iff] at hV hT ⊢
  have new (k t j) (g : (t,j) ∈ N k) : Launch (side k T).1 t j := (h.adds k t j).2 (Or.inr g)
  have carry (k t j) (g : Launch (side k T').1 t j) (ho : Off b t j) :
      Launch (side k T).1 t j := (same_iff.1 (h.same h' hs) k t j ho).2 g
  refine ⟨fun k t j ht g => ?_, fun t i j g g' => ?_⟩
  · rcases (h'.adds k t j).1 g with g1 | g1
    · exact hV.1 k t j ht g1
    · exact hT.1 k t j ht (new k t j g1)
  · rcases (h'.adds true t i).1 g with g1 | g1
    · rcases (h'.adds false t j).1 g' with g2 | g2
      · exact hV.2 t i j g1 g2
      · exact hT.2 t i j (carry true t i g (h.far _ _ g2 i)) (new false t j g2)
    · exact hT.2 t i j (new true t i g1) (carry false t j g' (h.far _ _ g1 j))

variable {C : ℝ → ℤ → AxisZ → AxisZ} {A : ℝ} {G : Set Pairs} {swap : Horizon → Pairs → Pairs}
  {fill : Horizon → Pairs → Clock × Clock → Pairs} {R : Type}
  {c : Clock × Clock → R → Clock × Clock}

/-- The output is kept exactly when the changed pair is clean. -/
lemma kept_iff (hC : Translates C) (op : Operations C A G swap fill) {z : Pairs} (hz : z ∈ G)
    {x : R} (h : Added b B N (lens hC A z.1 z.2) (target hC A c (z,x))) :
    (z,x) ∈ Kept hC A fill B c ↔
      Clean (z.1.1.1-A) (z.1.2.1-A) (values (target hC A c (z,x))) := by
  have e : (z,x) ∈ Kept hC A fill B c ↔ view C A (fill B z (target hC A c (z,x))) =
      values (target hC A c (z,x)) :=
    ⟨fun g => congrArg values g, fun g => Prod.ext (Subtype.ext (congrArg Prod.fst g))
      (Subtype.ext (congrArg Prod.snd g))⟩
  have f := h.filled
  rw [lens_view] at f
  have g := fill_exact (b := B) op hC hz (target hC A c (z,x))
  rw [f] at g
  exact e.trans (g.trans ⟨fun ⟨W, h1, h2⟩ => h1 ▸ h2, fun h => ⟨_, rfl, h⟩⟩)

/-- The clause `outside` of `Ordered.Patch.Operations` for the output: inputs with
the same fillings of b have outputs with the same fillings of b. -/
theorem output_outside (hC : Translates C) (op : Operations C A G swap fill)
    {z z' : Pairs} {x : R}
    (h : Added b B N (lens hC A z.1 z.2) (target hC A c (z,x)))
    (h' : Added b B N (lens hC A z'.1 z'.2) (target hC A c (z',x)))
    (hf : ∀ v, fill b z v = fill b z' v) :
    ∀ v, fill b (output hC A fill B c (z,x)) v = fill b (output hC A fill B c (z',x)) v := by
  rcases (op.outside b z z').1 hf with rfl | ⟨hz, hz', he, hs⟩
  · exact fun _ => rfl
  have hs' : SameOutside b (values (lens hC A z.1 z.2)) (values (lens hC A z'.1 z'.2)) := hs
  have hs'' : SameOutside b (values (lens hC A z'.1 z'.2)) (values (lens hC A z.1 z.2)) :=
    hs.symm
  have hk : (z,x) ∈ Kept hC A fill B c ↔ (z',x) ∈ Kept hC A fill B c := by
    rw [kept_iff hC op hz h, kept_iff hC op hz' h']
    have c1 := ((op.clean z).1 hz).2
    have c2 := ((op.clean z').1 hz').2
    rw [← he] at c2 ⊢
    exact ⟨h.clean h' hs' c2, h'.clean h hs'' c1⟩
  by_cases k : (z,x) ∈ Kept hC A fill B c
  · have k' := hk.1 k
    rw [output, output, ite_eq_left k, ite_eq_left k']
    refine (op.outside b _ _).2 (Or.inr ⟨(op.fill_good B z _ hz).1, (op.fill_good B z' _ hz').1,
      ((op.cuts B z _).2.trans he).trans (op.cuts B z' _).2.symm, ?_⟩)
    have e1 := congrArg values k
    have e2 := congrArg values k'
    rw [lens_view] at e1 e2
    rw [e1, e2]
    exact h.same h' hs'
  · rw [output, output, ite_eq_right k, ite_eq_right fun g => k (hk.2 g)]
    exact hf

end TetrominoDeposition.Exchange.Radii
