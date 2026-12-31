/-
Le Chen. The launches of a refilled axis: those of the new axis up to the horizon, and
those of the old one after it.
-/
module

public import TetrominoDeposition.Exchange.MatchTarget
public import TetrominoDeposition.Shells.Diameter.ReadOccurrence

@[expose] public section
noncomputable section

open Set Filter Topology Function

namespace TetrominoDeposition.Exchange.Match

open Cell (AxisZ Tag Horizon refill splice Copies exchangeAt fillAt)
open Shells Graphical

/-- Monotone counts are constant just before each positive time. -/
lemma left_const {f : Time → ℕ} (hf : Monotone f) (t : Time) :
    ∀ᶠ u in 𝓝[<] t, f u = leftLim f t := by
  have h := hf.tendsto_leftLim t
  rwa [nhds_discrete,tendsto_pure] at h

lemma left_value {f : Time → ℕ} {t : Time} {k : ℕ} (ht : 0 < t) (h : ∀ᶠ u in 𝓝[<] t, f u = k) :
    leftLim f t = k := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  exact leftLim_eq_of_tendsto (tendsto_const_nhds.congr' (h.mono fun _ h => h.symm))

/-- One spliced count: g up to b, then the increments of f. -/
lemma splice_jump {f g : Time → ℕ} (hf : Monotone f) (hg : Monotone g) (b : Time) {t : Time} (ht : 0 < t) :
    let k : Time → ℕ := fun u => ((g (min u b):ℤ) + ((f u:ℤ) - f (min u b))).toNat
    (leftLim k t < k t ↔ if t ≤ b then leftLim g t < g t else leftLim f t < f t) := by
  intro k
  have hn : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  split_ifs with hb
  · have h1 : ∀ u ≤ b, k u = g u := fun u hu => by simp [k,min_eq_left hu]
    rw [left_value (k := leftLim g t) ht (((left_const hg t).and self_mem_nhdsWithin).mono
      fun u hu => (h1 u ((le_of_lt hu.2).trans hb)).trans hu.1),h1 t hb]
  · rw [not_le] at hb
    have h1 : ∀ u, b ≤ u → k u = g b + (f u - f b) := fun u hu => by
      have := hf hu
      simp only [k,min_eq_right hu]
      omega
    have h2 : ∀ᶠ u in 𝓝[<] t, b < u ∧ f u = leftLim f t :=
      (show ∀ᶠ u in 𝓝[<] t, b < u from
        mem_of_superset (Ioo_mem_nhdsLT hb) fun u hu => hu.1).and (left_const hf t)
    obtain ⟨u,hu,hL⟩ := h2.exists
    have h3 := hf hu.le
    have h4 := hf hb.le
    rw [left_value (k := g b + (leftLim f t - f b)) ht (h2.mono fun u h => by
      rw [h1 u h.1.le,h.2]),h1 t hb.le]
    omega

/-- Every record is a monotone count. A refill keeps this, but not regularity. -/
def Counted (X : AxisZ) : Prop :=
  ∀ e : Bool, ∃ f : Tag → Time → ℕ, (∀ p, Monotone (f p)) ∧
    (if e then X.1 else X.2) = fun p u => (f p u:ℤ)

lemma counted {X : AxisZ} (hX : RegularAxis X) : Counted X := by
  intro e
  have hr := fun c i => (Diameter.streams_regular hX e c i).2.1
  refine ⟨fun p => Diameter.streams e p.2 X p.1,fun p => hr p.2 p.1,?_⟩
  obtain ⟨n,m,b,c,-,-,rfl⟩ := hX
  funext p u
  cases e <;> simp [Diameter.streams,Cell.storeField]

lemma Counted.refill {X Y : AxisZ} (hX : Counted X) (hY : Counted Y) (b : Horizon) :
    Counted (refill b X Y) := by
  intro e
  obtain ⟨f,hf,ef⟩ := hX e
  obtain ⟨g,hg,eg⟩ := hY e
  refine ⟨fun p u => g p (min u (b p)) + (f p u - f p (min u (b p))),fun p u w huw => ?_,?_⟩
  · have h1 := hg p (min_le_min_right (b p) huw)
    have h2 := hf p huw
    have h3 := hf p (min_le_left u (b p))
    have h4 := hf p (min_le_left w (b p))
    rcases le_total w (b p) with h | h
    · simp only [min_eq_left h,min_eq_left (huw.trans h)] at *
      omega
    · rcases le_total u (b p) with h' | h'
      · simp only [min_eq_right h,min_eq_left h'] at *
        omega
      · simp only [min_eq_right h,min_eq_right h'] at *
        omega
  · have e1 : (if e then (Cell.refill b X Y).1 else (Cell.refill b X Y).2) =
        splice b (if e then X.1 else X.2) (if e then Y.1 else Y.2) := by
      cases e <;> rfl
    rw [e1,ef,eg]
    funext p u
    have := hf p (min_le_left u (b p))
    simp only [splice]
    push_cast [Nat.cast_sub this]
    rfl

/-- The launches of a refilled axis. -/
theorem refill_launch {X Y : AxisZ} (hX : Counted X) (hY : Counted Y) (b : Horizon)
    (t : ℝ) (z : Tag) : Launch (refill b X Y) t z ↔
      if |t| ≤ b z then Launch Y t z else Launch X t z := by
  obtain ⟨f,hf,ef⟩ := hX (0 < t)
  obtain ⟨g,hg,eg⟩ := hY (0 < t)
  have e1 : (if 0 < t then (refill b X Y).1 else (refill b X Y).2) =
      splice b (if 0 < t then X.1 else X.2) (if 0 < t then Y.1 else Y.2) := by
    split_ifs <;> rfl
  simp only [decide_eq_true_eq] at ef eg
  simp only [Launch,ring,e1,ef,eg,Int.toNat_natCast]
  by_cases h0 : 0 < (|t|).toNNReal
  · have h1 := splice_jump (hf z) (hg z) (b z) h0
    have h2 : (|t|).toNNReal ≤ b z ↔ |t| ≤ b z := Real.toNNReal_le_iff_le_coe
    simp only [h2] at h1
    simp only [h0,true_and]
    exact h1
  · simp only [h0,false_and,ite_self]

/-- A refill reads the new axis only up to the horizon. -/
lemma refill_refill (b : Horizon) (X W Y : AxisZ) :
    refill b X (refill b W Y) = refill b X Y := by
  refine Prod.ext ?_ ?_ <;> funext p t <;> simp [refill,splice]

lemma side_fill (b : Horizon) (Z f : Copies) (k : Bool) :
    Variables.side k (fillAt b Z f) = refill b (Variables.side k Z) (Variables.side k f) := by
  cases k <;> rfl

/-- Assignment (k,l): the clocks of the copy l in the hole and of the copy k off it. -/
theorem assigned_launch {S : Variables.Scales} {r D : ℝ} {Z : Copies}
    (hZ : ∀ k, Counted (Variables.side k Z)) (k l : Bool) (t : ℝ) (z : Tag) :
    Launch (assigned S r D Z k l) t z ↔ if |t| ≤ hole S r D 1 z
      then Launch (Variables.side l Z) t z else Launch (Variables.side k Z) t z := by
  by_cases h : k = l
  · subst h
    simp [assigned]
  · have e : assigned S r D Z k l =
        refill (hole S r D 1) (Variables.side k Z) (Variables.side l Z) := by
      rw [assigned,ite_eq_right h]
      cases k <;> cases l <;> first | exact absurd rfl h | rfl
    rw [e]
    exact refill_launch (hZ k) (hZ l) _ t z

/-- The additions seen by the assignment (k,l): those of l in the hole, those of k off it. -/
def seen (S : Variables.Scales) (r D : ℝ) (pts : Bool → Set (ℝ × Tag)) (k l : Bool) :
    Set (ℝ × Tag) :=
  {q | if |q.1| ≤ hole S r D 1 q.2 then q ∈ pts l else q ∈ pts k}

/-- Adding launches commutes with the filling and the assignment, for additions off the
small hole. The filling itself, and the changed copies after it, need not be regular. -/
theorem assigned_adds {S : Variables.Scales} {r D h : ℝ} {Z Z' f : Copies}
    {pts : Bool → Set (ℝ × Tag)} (hZ : ∀ k, RegularAxis (Variables.side k Z))
    (hZ' : ∀ k, RegularAxis (Variables.side k Z'))
    (hf : ∀ k, RegularAxis (Variables.side k (fillAt (hole S r D h) Z f)))
    (ha : ∀ k t z, Launch (Variables.side k Z') t z ↔
      Launch (Variables.side k Z) t z ∨ (t,z) ∈ pts k)
    (ho : ∀ k, ∀ q ∈ pts k, (hole S r D h q.2:ℝ) < |q.1|) (k l : Bool) (t : ℝ) (z : Tag) :
    Launch (assigned S r D (fillAt (hole S r D h) Z' f) k l) t z ↔
      Launch (assigned S r D (fillAt (hole S r D h) Z f) k l) t z ∨
        (t,z) ∈ seen S r D pts k l := by
  have e {W : Copies} (k : Bool) : Variables.side k (fillAt (hole S r D h) W f) =
      refill (hole S r D h) (Variables.side k W)
        (Variables.side k (fillAt (hole S r D h) Z f)) := by
    rw [side_fill,side_fill,refill_refill]
  have cf := fun k => counted (hf k)
  have cf' : ∀ k, Counted (Variables.side k (fillAt (hole S r D h) Z' f)) := fun k => by
    rw [e]
    exact (counted (hZ' k)).refill (cf k) _
  have key (k : Bool) : Launch (Variables.side k (fillAt (hole S r D h) Z' f)) t z ↔
      Launch (Variables.side k (fillAt (hole S r D h) Z f)) t z ∨ (t,z) ∈ pts k := by
    rw [e (W := Z'),refill_launch (counted (hZ' k)) (cf k)]
    conv_rhs => rw [e (W := Z),refill_launch (counted (hZ k)) (cf k)]
    split_ifs with hb
    · exact (or_iff_left fun hq => (ho k _ hq).not_ge hb).symm
    · exact ha k t z
  rw [assigned_launch cf',assigned_launch cf]
  simp only [seen,mem_ofPred_eq]
  split_ifs
  exacts [key l,key k]

end TetrominoDeposition.Exchange.Match
