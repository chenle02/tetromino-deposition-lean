/-
Le Chen. T:sh-order, I13e–g. Increasing events on an arbitrary finite set of sites.
Adapted from Lines.Request. Book, Chapter 20. Adapts Sh.AnchorCrossings.Condition.Increasing.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Comparison
public import TetrominoDeposition.Shells.Lines.Request

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Upright.Crossing

open Graphical Shells Shells.Insertion Shells.Lines
open Cell (AxisZ Tag)
open Shells.Diameter (Region)
open Shells.Common (plant blank blank_regular blank_quiet plant_spec point_added QuietEnds)

namespace BoxLaw
open Shells.Common

def box (u : ℝ) (b : Band) : Region := ⟨u,u+b.span,b.sites⟩

def request (u : ℝ) (b : Band) (A : Set AxisZ) : Request :=
  ⟨b,(fun d => plant u d blank) ⁻¹' A⟩

variable {u : ℝ} {b : Band} {R : Region} {A : Set AxisZ} {X : AxisZ}

/-- Points at distinct quiet times can be added one after the other. -/
lemma insert_points (hl : R.Local (fun X => X ∈ A)) (hi : R.Increasing A) (hx : RegularAxis X) (hX : X ∈ A) {f : ℕ → Point}
    {n : ℕ} (hin : ∀ i < n, u+(f i).1 ∈ Ioo R.lo R.hi ∧ (f i).2.1 ∈ R.sites)
    (hd : ∀ i j, i < j → j < n → (f i).1 < (f j).1)
    (hq : ∀ i < n, ∀ w, ¬ Launch X (u+(f i).1) w) :
    plant u (n,f) X ∈ A ∧ RegularAxis (plant u (n,f) X) ∧
      ∀ t z, Launch (plant u (n,f) X) t z ↔
        Launch X t z ∨ (t ≠ 0 ∧ ∃ i < n, t = u+(f i).1 ∧ z = (f i).2) := by
  induction n with
  | zero => simpa [plant_zero] using And.intro hX hx
  | succ n ih =>
    obtain ⟨hm,hr,hj⟩ := ih (fun i hj => hin i (Nat.lt_succ_of_lt hj))
      (fun i j hij hj => hd i j hij (Nat.lt_succ_of_lt hj))
      (fun i hi => hq i (Nat.lt_succ_of_lt hi))
    have hs (w : Tag) : ¬ Launch (plant u (n,f) X) (u+(f n).1) w := by
      intro h
      rcases (hj _ _).mp h with hu | ⟨_,i,hi,he,_⟩
      · exact hq n (Nat.lt_succ_self n) w hu
      · exact (hd i n hi (Nat.lt_succ_self n)).ne (add_left_cancel he.symm)
    rw [plant_succ]
    obtain ⟨hy,h⟩ := point_step (z := (f n).2) hr hs
    refine ⟨?_,hy,fun t z => ?_⟩
    · by_cases h₀ : u+(f n).1 = 0
      · refine (Iff.of_eq (hl _ _ hr hy fun t _ z _ => ?_)).mp hm
        rw [h]
        exact ⟨.inl,fun hh => hh.elim id fun k => (k.1 (k.2.1.trans h₀)).elim⟩
      · obtain ⟨ht,hz⟩ := hin n (Nat.lt_succ_self n)
        refine hi _ _ hr hy (u+(f n).1) ht (f n).2 hz hs (fun t z => ?_) hm
        rw [h]
        exact or_congr_right ⟨fun k => k.2,fun k => ⟨k.1 ▸ h₀,k⟩⟩
    · rw [h,hj]
      constructor
      · rintro ((ht | ⟨h₀,i,hi,he⟩) | ⟨h₀,he⟩)
        · exact .inl ht
        · exact .inr ⟨h₀,i,Nat.lt_succ_of_lt hi,he⟩
        · exact .inr ⟨h₀,n,Nat.lt_succ_self n,he⟩
      · rintro (ht | ⟨h₀,i,hi,he⟩)
        · exact .inl (.inl ht)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
          · exact .inl (.inr ⟨h₀,i,hi,he⟩)
          · exact .inr ⟨h₀,he⟩

/-- The request of an increasing event is increasing on codes. -/
lemma event_increasing (hl : (box u b).Local (fun X => X ∈ A))
    (hi : (box u b).Increasing A) :
    ∀ d e, Proper (request u b A).band d → Proper (request u b A).band e →
      Extends d e → d ∈ (request u b A).event → e ∈ (request u b A).event := by
  intro d e hd he hde h
  let B := (request u b A).band
  let x := delta B d e
  obtain ⟨hp,hh⟩ := delta_exact (b := B) (x := d) he
  obtain ⟨hrd,hld⟩ := plant_spec (u := u) blank_regular hd (fun _ _ _ => blank_quiet _)
  obtain ⟨hre,hle⟩ := plant_spec (u := u) blank_regular he (fun _ _ _ => blank_quiet _)
  have hq : ∀ t z, Added (u,0) x t z → ∀ w, ¬ Launch (plant u d blank) t w := by
    intro t z hz w hw
    obtain ⟨h₁,h₂⟩ := (hh _ _).mp hz
    rcases (hld t w).mp hw with hw | ⟨_,hw⟩
    · exact blank_quiet _ _ hw
    · exact h₂ (proper_tag he (hde _ _ hw) h₁ ▸ hw)
  obtain ⟨hrx,hlx⟩ := plant_spec (u := u) hrd hp hq
  have hm : plant u x (plant u d blank) ∈ A := by
    have hin (i : ℕ) (hi : i < x.1) :
        u + (x.2 i).1 ∈ Ioo (box u b).lo (box u b).hi ∧ (x.2 i).2.1 ∈ (box u b).sites := by
      obtain ⟨⟨ha,hb⟩,hy⟩ := hp.1 i hi
      exact ⟨⟨lt_add_of_pos_right _ ha,add_lt_add_right hb _⟩,hy⟩
    refine (insert_points (f := x.2) hl hi hrd h hin hp.2.1 fun i hi w => ?_).1
    exact hq _ (x.2 i).2 (point_added.mpr ⟨i,hi,rfl,rfl⟩) w
  refine (Iff.of_eq (hl _ _ hrx hre fun t _ z _ => ?_)).mp hm
  rw [hlx,hld,hle]
  have hb := blank_quiet t z
  have h₁ : Added (u,0) x t z ↔ Added (u,0) e t z ∧ ¬ Added (u,0) d t z := hh _ _
  have h₂ : Added (u,0) d t z → Added (u,0) e t z := hde _ _
  rw [h₁]
  tauto

end BoxLaw

end TetrominoDeposition.Sh.Upright.Crossing
