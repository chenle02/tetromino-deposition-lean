/-
Le Chen. L:mix-shell, two fields that show the same in one shell at the sites of a window. A
path in the shell that stays in the window is a path of both. Port of Shells/Variables
{FaceMatch, PathMatch} to sticky radii. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Shell.Exchange
public import TetrominoDeposition.Shells.Variables.PathCost

@[expose] public section
noncomputable section

open Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.Shell

open Ages (Diagram)
open Cell (RecordZ AxisZ Tag)
open Graphical (Time)
open Shells (History Layer Endpoints Launch RegularAxis IsLayer Required time)
open Shells.Variables (Band side inner outer left right Trace channel channel_mono channel_value
  axis_trace on_sign Box nearSite required_layers time_mono)

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The two fields show the same in the shell I at the sites within w. -/
def Agree (I : Band) (w : ℝ) (Y Z : AxisZ) : Prop :=
  ∀ p : Tag, |(p.1:ℝ)| ≤ w → ageHalf X I Y p = ageHalf X I Z p

variable {X} {I : Band} {w : ℝ} {Y Z : AxisZ}

lemma Agree.symm (h : Agree X I w Y Z) : Agree X I w Z Y := fun p hp => (h p hp).symm

lemma at_ageCrop (x : RecordZ) (p : Tag) {u : Time} (hl : X.physical (inner I) ≤ u)
    (hu : u ≤ X.physical (outer I)) :
    ageCrop X I x p (u - X.physical (inner I)) = x p u - x p (X.physical (inner I)) := by
  rw [physical_outer, add_comm] at hu
  rw [ageCrop, min_eq_left (tsub_le_iff_right.mpr hu), add_tsub_cancel_of_le hl]

lemma jump_agree {x y : RecordZ} (hx : Trace x) (hy : Trace y) {p : Tag}
    (he : ageCrop X I x p = ageCrop X I y p) {t : Time} (hl : X.physical (inner I) < t)
    (hu : t ≤ X.physical (outer I)) :
    Graphical.ring (fun i => channel x i p.2) p.1 t ↔
      Graphical.ring (fun i => channel y i p.2) p.1 t := by
  have hlt : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨_, hl⟩
  have hv (f : Time → ℕ) (hm : Monotone f) : ∀ᶠ u in 𝓝[<] t, f u = leftLim f t :=
    (hm.tendsto_leftLim t).eventually (show ∀ᶠ a in 𝓝 (leftLim f t), a = leftLim f t by simp)
  obtain ⟨u, ⟨hau, hut⟩, ex, ey⟩ :=
    ((show ∀ᶠ u in 𝓝[<] t, u ∈ Ioo (X.physical (inner I)) t from Ioo_mem_nhdsLT hl).and
      ((hv _ (channel_mono hx p.1 p.2)).and (hv _ (channel_mono hy p.1 p.2)))).exists
  have diff (r : Time) (a : X.physical (inner I) ≤ r) (b : r ≤ X.physical (outer I)) :
      (channel x p.1 p.2 r : ℤ) - x p (X.physical (inner I)) =
        (channel y p.1 p.2 r : ℤ) - y p (X.physical (inner I)) := by
    rw [channel_value hx p, channel_value hy p, ← at_ageCrop x p a b, ← at_ageCrop y p a b, he]
  have hu' := diff u hau.le (hut.le.trans hu)
  have ht' := diff t hl.le hu
  unfold Graphical.ring
  rw [← ex, ← ey]
  apply and_congr_right'
  change channel x p.1 p.2 u < channel x p.1 p.2 t ↔ channel y p.1 p.2 u < channel y p.1 p.2 t
  omega

lemma launch_agree (he : Agree X I w Y Z) (hy : RegularAxis Y) (hz : RegularAxis Z)
    (cy : ageClear X I Y) (cz : ageClear X I Z) {t : ℝ} {z : Tag} (hl : left I ≤ X.α * t)
    (hu : X.α * t ≤ right I) (hw : |(z.1:ℝ)| ≤ w) : Launch Y t z ↔ Launch Z t z := by
  have hα := X.pos
  have back {b : ℝ} (h : b = X.α * t) : b / X.α = t := by rw [h, mul_div_cancel_left₀ _ hα.ne']
  rcases hl.eq_or_lt with h | hl
  · rw [← back h]
    exact iff_of_false (cy z).1 (cz z).1
  rcases hu.eq_or_lt with h | hu
  · rw [← back h.symm]
    exact iff_of_false (cy z).2 (cz z).2
  obtain ⟨ha, hb, hs⟩ := on_sign hl hu
  simp only [mul_pos_iff_of_pos_left hα] at hs
  rw [abs_mul, abs_of_pos hα] at ha hb
  have h0 := inner_nonneg I
  have hpos : 0 < |t| := pos_of_mul_pos_right (h0.trans_lt ha) hα.le
  unfold Launch
  dsimp only
  rw [hs Y, hs Z]
  refine jump_agree (axis_trace hy I.1) (axis_trace hz I.1) (he z hw) ?_ ?_
  · exact (Real.toNNReal_lt_toNNReal_iff hpos).mpr ((div_lt_iff₀' hα).2 ha)
  · exact Real.toNNReal_mono ((le_div_iff₀' hα).2 hb)

lemma required_agree {a b : Layer} {i : ℤ} {tag : Option Tag} (he : Agree X I w Y Z)
    (hy : RegularAxis Y) (hz : RegularAxis Z) (cy : ageClear X I Y) (cz : ageClear X I Z)
    (hl : left I ≤ X.α * time a) (hu : X.α * time b ≤ right I) (hi : nearSite w i)
    (hr : Required Y none i a b tag) : Required Z none i a b tag := by
  rcases hr with ⟨t, e, h, rfl, rfl, rfl⟩ | h
  · exact .inl ⟨t, e, (launch_agree (z := (i,e)) he hy hz cy cz hl hu hi).mp h, rfl, rfl, rfl⟩
  · exact .inr h

/-- A path in the shell and in the window is a path of the other field. -/
theorem valid_agree {p : History} (he : Agree X I w Y Z) (hy : RegularAxis Y)
    (hz : RegularAxis Z) (cy : ageClear X I Y) (cz : ageClear X I Z)
    (hl : left I ≤ X.α * time p.first) (hu : X.α * time p.last ≤ right I) (hb : Box p none w)
    (hp : p.Valid Y none) : p.Valid Z none := by
  have hα := X.pos.le
  obtain ⟨ha, hz', hle, ho, hsteps, hall⟩ := hp
  refine ⟨ha, hz', hle, ho, ?_, ?_⟩
  · intro d hd
    obtain ⟨had, hdz, a, ha, hr⟩ := hsteps d hd
    obtain ⟨ht, _, hi, _⟩ := required_layers hr
    exact ⟨had, hdz, a, ha, required_agree he hy hz cy cz
      (hl.trans (mul_le_mul_of_nonneg_left (time_mono ha) hα))
      ((mul_le_mul_of_nonneg_left (time_mono hdz) hα).trans hu)
      (hb a ⟨hi, ha, ht.le.trans hdz⟩) hr⟩
  · intro a b z ha hbp hr
    obtain ⟨ht, _, hi, _⟩ := required_layers hr
    exact hall a b z ha hbp (required_agree he.symm hz hy cz cy
      (hl.trans (mul_le_mul_of_nonneg_left (time_mono ha) hα))
      ((mul_le_mul_of_nonneg_left (time_mono hbp) hα).trans hu)
      (hb a ⟨hi, ha, ht.le.trans hbp⟩) hr)

end TetrominoDeposition.Mix.Shell
