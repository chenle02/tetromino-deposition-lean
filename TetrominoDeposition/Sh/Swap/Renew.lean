/- Le Chen. J1–J3. Read the two matching assignments against one reference array. -/
module

public import TetrominoDeposition.Sh.Swap.Earlier
public import TetrominoDeposition.Exchange.Radii.Renew

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)

private lemma difference {z x y : WithBot ℝ} {a b : ℝ} (hz : z ≠ ⊥)
    (hx : x = z + ↑a) (hy : y = z + ↑b) : x ≠ ⊥ ∧ y = x + ↑(b-a) := by
  subst x y
  rw [add_assoc,← WithBot.coe_add,add_sub_cancel]
  exact ⟨by simp [hz],rfl⟩

namespace Trial

lemma Arrays.relative {V : Vacancy.Windows} {s u v : Vacancy.Trial}
    (hu : Arrays V s u) (hv : Arrays V s v) : Arrays V u v := by
  constructor
  · intro J
    obtain ⟨a,ha⟩ := hu.1 J
    obtain ⟨b,hb⟩ := hv.1 J
    exact ⟨b-a,fun i hi => difference (ha i hi).1 (ha i hi).2 (hb i hi).2⟩
  obtain ⟨a,ha⟩ := hu.2
  obtain ⟨b,hb⟩ := hv.2
  exact ⟨b-a,fun i hi => difference (ha i hi).1 (ha i hi).2 (hb i hi).2⟩

variable {t : Trial} {R : Type} [MeasurableSpace R] {κ : Measure R}
  {c : Changes R} {C p : ℝ} {j i b : ℕ} {x y : Pairs} {G : Set Pairs}

def Filled (t : Trial) (j : ℕ) (x : Pairs) : Prop :=
  ∀ᵐ f ∂t.M.fresh, t.viewAt ((t.patch j).fill x f) =
    Cell.fillAt (t.B.hole j) (t.viewAt x) (values f)

def Near (t : Trial) (j : ℕ) (x y : Pairs) : Prop :=
  ∀ k r z, |r| ≤ radius j/2 →
    (Launch (side k (t.viewAt x)) r z ↔ Launch (side k (t.viewAt y)) r z)

lemma near_change (hc : ChangesAt t.B t.M t.n κ c C) (hj : j ∈ t.indices)
    {a : R} (ha : t.exactAt c j x a) : t.Near j (t.change c j x a) x := by
  obtain ⟨_,H⟩ := (hc j hj).1
  rw [ha.1]
  exact fun k r z hr => Radii.output_near t.M.translates H (x,a) k hr z

lemma inner_near (hg : t.B.Geometry) (hn : t.Near j y x) (h : y ∈ t.inner j) :
    x ∈ t.inner j :=
  Radii.inside_reads t.M.translates rfl (by unfold radius; positivity)
    (show t.B.h < 1/2 by linarith [hg.2.2.1.2]) y x hn h

lemma shell_refill (hg : t.B.Geometry) (hU : t.B.ShellInput t.M)
    (op : Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (hd : t.covers j) (hs : x ∈ t.shells j) (hn : t.Near j y x)
    (hx : t.Filled j x) (hy : t.Filled j y) :
    ∀ᵐ f ∂t.M.fresh, (t.patch j).fill y f ∈ t.inner j → (t.patch j).fill x f ∈ t.shells j := by
  filter_upwards [hx,hy] with f hf hf' h
  have he : ∀ v, (t.patch j).fill ((t.patch j).fill x f) v = (t.patch j).fill x v :=
    op.overwrite _ _ _
  obtain ⟨_,e,he'⟩ := hd
  unfold shells at hs ⊢
  rw [(hU.1.split _ hg.1 _ _ t.B.h j).2.2.2.2] at hs ⊢
  exact ⟨inner_near hg (Radii.filled_near t.M.translates hn hf' hf) h,
    (Radii.outside_reads (S := t.B.S) op rfl he' _ _ he).2 hs.2⟩

lemma safe_of_match (hg : t.B.Geometry) (hU : t.B.ShellInput t.M)
    (op : Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (hd : t.covers j) (hs : x ∈ t.shells j) (hn : t.Near j y x)
    (hx : t.Filled j x) (hy : t.Filled j y)
    (h : ∀ᵐ f ∂t.M.fresh, (t.patch j).fill x f ∈ t.shells j →
      let u := (t.patch j).fill y f
      ∀ k l, t.Works j (t.assigned j u k l) ∧
        Arrays (t.B.windows j) (t.original x l) (t.assigned j u k l)) :
    y ∈ Ordered.safe t.M.fresh (t.patch j) := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [shell_refill hg hU op hd hs hn hx hy,h] with f hf h' hbad
  have hh := h' (hf hbad.1)
  exact hbad.2 fun l => ⟨fun k => (hh k l).1,
    Arrays.relative (hh true l).2 (hh false l).2⟩

lemma same_weight (hg : t.B.Geometry) (hl : 1 ≤ t.L) (hn : t.Near j y x)
    (hx : ∀ k, t.Works j (t.original x k)) (hy : y ∈ (t.patch j).joint)
    (h : t.diagonal j x y) : t.weights x = t.weights y := by
  funext k
  have hu : t.Works j (t.original y k) := by simpa only [assigned,ite_true] using (hy k).1 k
  refine local_weight hl (hx k) hu (h k) ?_
  intro r i h1 h2 _
  have hr (z : Pairs) (hz : t.Works j (t.original z k)) :
      r ≤ ((t.original z k).rest : ℝ) := by
    have e := ((Vacancy.SquareWindows.place_le (t.original z k)).mpr h2).trans hz.2.2.1.2.2.2.2.2
    have b : r - ((t.original z k).rest : ℝ) ≤ -((0 : Time) : ℝ) :=
      Prod.Lex.monotone_fst _ _ e
    simpa using b
  have hr' : |r| ≤ radius j/2 := by
    have h3 : -(t.B.h * radius j) ≤ r := Prod.Lex.monotone_fst _ _ h1
    have h4 : r ≤ t.B.h * radius j := Prod.Lex.monotone_fst _ _ h2
    exact (abs_le.mpr ⟨h3,h4⟩).trans (by
      nlinarith [hg.2.2.1.2,show 0 < radius j by unfold radius; positivity])
  rw [launch_view k (hx k).1 (hx k).2.1 (hr x (hx k)) i,launch_view k hu.1 hu.2.1 (hr y hu) i]
  exact (hn k r (i,true) hr').symm

end Trial

end TetrominoDeposition.Sh.Swap
