/-
Le Chen. A2, Chapter 20. Simultaneous short connections at both ends. Adapted from
Shells/Free/{Objects,BridgeRead,BridgeInsert,BridgeProof} for the square reward.
-/
module

public import TetrominoDeposition.Sh.CutMass.Addition.FreeWords
public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Test

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Addition

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Free (Between bin anchor cuts cuts_countable)

open Diameter (Visible Region)
open Anchor (pay)
open Refill (cost)
open Crossing.Slab (ShortAt)
open Shells.Free (bridge_displacement)

def Bridges (S : Scales) (v C a s : ℝ) (z i j : ℤ) (X : AxisZ) : Prop :=
  (∀ l ∈ cuts a s, ∀ x ∈ bin S s z i, ∃ p,
    Endpoints X none (before (a-s)) (before l) (anchor S s z i) x p ∧ cost v p ≤ C*S.B s) ∧
  ∀ u ∈ cuts a s, ∀ y ∈ bin S s z j, ∃ p,
    Endpoints X none (after u) (before (a-s+3*s)) y (anchor S s z j) p ∧ cost v p ≤ C*S.B s

def Connectors (μ : Measure AxisZ) (S : Scales) (v : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℝ in atTop, ∀ a : ℝ, ∀ z i j : ℤ, ∃ F : Set AxisZ,
    Reads (Bridges S v C a s z i j) F ∧ (∀ D : Diameter.Region, D.Increasing F) ∧
      1/2 ≤ μ.real F

private lemma bridge_at (v A : ℝ) (a b : Layer) (i j : ℤ) :
    Visible id (fun X => ∃ p, Endpoints X none a b i j p ∧ cost v p ≤ A) := by
  have h : Visible id (fun X => ∃ p : History, p.Across X none a b ∧ p.start = i ∧
      p.finish = j ∧ v * (time b - time a) - pay p ≤ A) := by
    refine Crossing.Slab.III2.Panel.visible_path fun p hp =>
      (Visible.of_meas (measurableSet_eq_fun hp.start measurable_const)).and
        ((Visible.of_meas (measurableSet_eq_fun hp.finish measurable_const)).and ?_)
    exact Visible.of_meas (measurableSet_le (measurable_const.sub hp.reward) measurable_const)
  refine h.congr fun X _ => ⟨?_,?_⟩
  · rintro ⟨p,hp,hi,hj,hs⟩
    exact ⟨p,⟨hp,hi,hj⟩,by rwa [cost,History.duration,hp.2.2,hp.2.1]⟩
  · rintro ⟨p,⟨hp,hi,hj⟩,hs⟩
    exact ⟨p,hp,hi,hj,by rwa [cost,History.duration,hp.2.2,hp.2.1] at hs⟩

private lemma bridge_all {ι : Type} {J : Set ι} (hJ : J.Countable) {E : ι → AxisZ → Prop}
    (h : ∀ i, Visible id (E i)) : Visible id (fun X => ∀ i ∈ J, E i X) := by
  have := hJ.to_subtype
  have he : Visible id (fun X => ∀ i : J, E i X) := Visible.all (fun i => h i.val)
  exact he.congr fun _ _ => by simp only [Subtype.forall]

lemma bridge_read (S : Scales) (v C a s : ℝ) (z i j : ℤ) :
    ∃ F : Set AxisZ, Reads (Bridges S v C a s z i j) F := by
  change Visible id (Bridges S v C a s z i j)
  unfold Bridges
  exact (bridge_all (cuts_countable a s) fun l =>
    bridge_all (Set.to_countable _) fun x => bridge_at _ _ _ _ _ _).and
    (bridge_all (cuts_countable a s) fun u =>
      bridge_all (Set.to_countable _) fun y => bridge_at _ _ _ _ _ _)

variable {X Y : AxisZ} {t : ℝ} {z : Cell.Tag}

/-- A new launch can be taken as a rewarded stay without changing
either face of a connection. -/
private lemma bridge_insert_at (h : Cutting X) (h' : Cutting Y)
    (hquiet : ∀ u, ¬ Launch X t u)
    (hnew : ∀ s u, Launch Y s u ↔ Launch X s u ∨ (s = t ∧ u = z))
    {v A : ℝ} {a b : Layer} {i j : ℤ}
    (hp : ∃ p, Endpoints X none a b i j p ∧ cost v p ≤ A) :
    ∃ p, Endpoints Y none a b i j p ∧ cost v p ≤ A := by
  obtain ⟨p,⟨hp,hi,hj⟩,hs⟩ := hp
  obtain ⟨q,hq,hx,hy,_,he⟩ := Selected.stay_insert h h' hquiet hnew hp
  refine ⟨q,⟨hq,hx.trans hi,hy.trans hj⟩,le_trans ?_ hs⟩
  rw [cost,cost,History.duration,History.duration,hq.2.2,hq.2.1,
    hp.2.2,hp.2.1]
  have hm := pay_mono hp.1 hq.1 (hq.2.1.trans hp.2.1.symm).le (hp.2.2.trans hq.2.2.symm).le
    (fun c hc => he c hc.1 (by rw [← hp.2.1,← hp.2.2]; exact hc.2))
    (fun s u hh => (hnew s u).mpr (.inl hh))
  exact sub_le_sub_left hm _

lemma bridge_increasing (hc : ∀ X, RegularAxis X → Cutting X)
    {S : Scales} {v C a s : ℝ} {u i j : ℤ} {F : Set AxisZ}
    (hf : Reads (Bridges S v C a s u i j) F) (D : Region) : D.Increasing F := by
  intro X Y hX hY t _ z _ hq hn hx
  obtain ⟨h₁,h₂⟩ := (hf.2 X hX).mp hx
  apply (hf.2 Y hY).mpr
  exact ⟨fun l hl x hx => bridge_insert_at (hc X hX) (hc Y hY) hq hn (h₁ l hl x hx),
    fun r hr y hy => bridge_insert_at (hc X hX) (hc Y hY) hq hn (h₂ r hr y hy)⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure AxisZ} {f : Ω → AxisZ} {S : Scales} {g : ℝ → ℝ}

private lemma bridge_probability (hf : MeasurePreserving f P μ) {E : Set AxisZ}
    (he : MeasurableSet E) {A B : Set Ω} (ha : P.real A ≤ 1/4) (hb : P.real B ≤ 1/4)
    (h : ∀ᵐ ω ∂P, ω ∉ A → ω ∉ B → f ω ∈ E) :
    1/2 ≤ μ.real E := by
  have hu : P.real (f ⁻¹' E)ᶜ ≤ P.real (A ∪ B) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [h] with ω hw he'
    exact or_iff_not_imp_left.mpr fun hA => Classical.byContradiction fun hB => he' (hw hA hB)
  rw [probReal_compl_eq_one_sub (hf.measurable he)] at hu
  rw [measureReal_def,← hf.measure_preimage he.nullMeasurableSet]
  change 1/2 ≤ P.real (f ⁻¹' E)
  linarith only [hu,measureReal_union_le (μ := P) A B,ha,hb]

private lemma link {a b : Layer} {i j : ℤ} {v K : ℝ}
    (h : Crossing.Slab.Link X v a b i j K) :
    ∃ p, Endpoints X none a b i j p ∧ cost v p ≤ K := by
  obtain ⟨p,hp,hi,hj,hc⟩ := h
  exact ⟨p,⟨hp,hi,hj⟩,hc⟩

/-- On a single slab of length 3s, III.1 supplies all the connections
needed at the countable cuts, separately about each bin anchor. -/
lemma connectors (hf : MeasurePreserving f P μ) (hr : ∀ᵐ ω ∂P, RegularAxis (f ω))
    (hc : ∀ X, RegularAxis X → Cutting X) (h : S.Physical g)
    (hj : ShortAt P f S g) : Connectors μ S (g 0) := by
  obtain ⟨C,k,hC,_,H⟩ := hj 3 (by norm_num)
  obtain ⟨u,hu,hu'⟩ := Interior.exit_tail (le_max_left (1:ℝ) C) (show (0:ℝ) < 1/4 by norm_num)
  have h0 : 0 < u := zero_lt_one.trans_le hu
  have hsmall : C * Real.exp (-u) ≤ 1/4 :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le).trans hu'
  refine ⟨C*u^k,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (C*u^k), eventually_ge_atTop S.t₀] with s hs h₀ a z i j
  have hs' := h.t₀_ge.trans h₀
  obtain ⟨E,hE⟩ := bridge_read S (g 0) (C*u^k) a s z i j
  refine ⟨E,hE,bridge_increasing hc hE,?_⟩
  have htail (y : ℤ) := (H (a-s) y u s hu hs).trans hsmall
  refine bridge_probability hf hE.1 (htail (anchor S s z i)) (htail (anchor S s z j)) ?_
  filter_upwards [hr] with ω hx hi hj
  apply (hE.2 _ hx).mpr
  have hB := sq_nonneg (S.B s)
  constructor
  · intro l hl x hx'
    obtain ⟨hl',hl''⟩ := hl.1
    have hd := bridge_displacement hx'
    change |(x:ℝ) - anchor S s z i| ≤ S.B s ^ 2 at hd
    rw [show C*u^k*S.B s = C*S.B s*u^k by ring]
    apply link
    refine (not_not.mp hi) (before (a-s)) (before l) (anchor S s z i) x (.inl rfl) (.inl rfl) le_rfl ?_ ?_ ?_ ?_ ?_
    · change l ≤ a-s+3*s
      linarith
    · change s/2 ≤ l-(a-s)
      linarith
    · change l-(a-s) ≤ 2*s
      linarith
    · rw [sub_self, abs_zero]
      positivity
    · linarith
  · intro l hl x hx'
    obtain ⟨hl',hl''⟩ := hl.1
    have hd := bridge_displacement hx'
    change |(x:ℝ) - anchor S s z j| ≤ S.B s ^ 2 at hd
    rw [show C*u^k*S.B s = C*S.B s*u^k by ring]
    apply link
    refine (not_not.mp hj) (after l) (before (a-s+3*s)) x (anchor S s z j) (.inr (.inl rfl)) (.inl rfl) ?_ le_rfl ?_ ?_ ?_ ?_
    · change a-s ≤ l
      linarith
    · change s/2 ≤ a-s+3*s-l
      linarith
    · change a-s+3*s-l ≤ 2*s
      linarith
    · linarith
    · rw [sub_self, abs_zero]
      positivity

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Addition
