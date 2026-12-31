/-
Le Chen. A local event that no added launch destroys is a request for the insertion, with
its own probability as mass. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.BandRequest
public import TetrominoDeposition.Shells.Common.PointProof
public import TetrominoDeposition.Shells.Insertion.AtomExtra

@[expose] public section
noncomputable section

open MeasureTheory Function Set

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open Diameter (Region)
open Insertion
open Common

variable {u b y W : ℝ} {A : Set AxisZ} {X : AxisZ} {read : Reader}

/-- Read from the launches alone, and kept by every single insertion. -/
structure Lasting (A : Set AxisZ) : Prop where
  same : ∀ X Y, RegularAxis X → RegularAxis Y → (∀ t z, Launch X t z ↔ Launch Y t z) →
    X ∈ A → Y ∈ A
  one : ∀ D : Region, D.Increasing A

theorem lasting_of_local {D : Region} (hl : D.Local (fun X => X ∈ A))
    (h : ∀ D : Region, D.Increasing A) : Lasting A :=
  ⟨fun X Y hx hy he hX => (Iff.of_eq (hl X Y hx hy fun t _ z _ => he t z)).mp hX,h⟩

/-- Points at distinct quiet times can be added one after the other. -/
theorem Lasting.points (hA : Lasting A) (hx : RegularAxis X) (hX : X ∈ A) {f : ℕ → Point}
    {n : ℕ} (hd : ∀ i j, i < j → j < n → (f i).1 < (f j).1)
    (hq : ∀ i < n, ∀ w, ¬ Launch X (u+(f i).1) w) :
    plant u (n,f) X ∈ A ∧ RegularAxis (plant u (n,f) X) ∧
      ∀ t z, Launch (plant u (n,f) X) t z ↔
        Launch X t z ∨ (t ≠ 0 ∧ ∃ i < n, t = u+(f i).1 ∧ z = (f i).2) := by
  induction n with
  | zero => simpa [plant_zero] using And.intro hX hx
  | succ n ih =>
    obtain ⟨hm,hr,hj⟩ := ih (fun i j hij hj => hd i j hij (Nat.lt_succ_of_lt hj))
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
      · refine hA.same _ _ hr hy (fun t z => ?_) hm
        rw [h]
        exact ⟨.inl,fun hh => hh.elim id fun k => (k.1 (k.2.1.trans h₀)).elim⟩
      · refine hA.one ⟨u+(f n).1-1,u+(f n).1+1,univ⟩ _ _ hr hy (u+(f n).1)
          ⟨sub_one_lt _,lt_add_one _⟩ (f n).2 trivial hs (fun t z => ?_) hm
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

/-- The request of a lasting event is increasing on codes. -/
theorem Lasting.increasing (hA : Lasting A) :
    ∀ d e, Proper (ask u b y W A).band d → Proper (ask u b y W A).band e →
      Extends d e → d ∈ (ask u b y W A).event → e ∈ (ask u b y W A).event := by
  intro d e hd he hde h
  let B := (ask u b y W A).band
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
    refine (hA.points (n := x.1) (f := x.2) hrd h hp.2.1 fun i hi w => ?_).1
    exact hq _ (x.2 i).2 (point_added.mpr ⟨i,hi,rfl,rfl⟩) w
  refine hA.same _ _ hrx hre (fun t z => ?_) hm
  rw [hlx,hld,hle]
  have hb := blank_quiet t z
  have h₁ : Added (u,0) x t z ↔ Added (u,0) e t z ∧ ¬ Added (u,0) d t z := hh _ _
  have h₂ : Added (u,0) d t z → Added (u,0) e t z := hde _ _
  rw [h₁]
  tauto

/-- On quiet ends the request asks for the event itself. -/
theorem ask_iff (hr : Extraction read) (hb : 0 < b)
    (hl : (Region.mk u (u+b) (siteWindow y W)).Local (fun X => X ∈ A))
    (hx : RegularAxis X) (hq : QuietEnds u b X) :
    X ∈ SuccessAt read (ask u b y W A) (u,0) ↔ X ∈ A := by
  obtain ⟨hc,ht⟩ := copy_launch (u := u) (W := W) (y := y) hr hb hx
  change copyBand read u b y W X ∈ A ↔ X ∈ A
  refine Iff.of_eq (hl _ _ hc hx fun t h z hz => ?_)
  exact (ht t z).trans ⟨fun k => k.2.2,fun k => ⟨inside_open hq h k,hz,k⟩⟩

/-- The clocks are a random record f, regular almost surely. A condition almost surely
under the law of f on AxisZ would never hold. -/
theorem ask_mass {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → AxisZ}
    (hf : AEMeasurable f P) (hr : Extraction read) (hb : 0 < b) (hA : MeasurableSet A)
    (hl : (Region.mk u (u+b) (siteWindow y W)).Local (fun X => X ∈ A))
    (hP : ∀ᵐ ω ∂P, RegularAxis (f ω) ∧ QuietEnds u b (f ω))
    (hm : (P.map f).map (read (strip b y W) (u,0)) = localLaw (P.map f) read (strip b y W)) :
    mass (P.map f) read (ask u b y W A) = P.map f A := by
  change localLaw (P.map f) read (strip b y W) (ask u b y W A).event = _
  have hn : Measurable (read (strip b y W) (u,0)) := local_meas (u := u) (y := y) (W := W) hr hb
  rw [← hm,Measure.map_apply hn (ask_meas hA),
    Measure.map_apply_of_aemeasurable hf (hn (ask_meas hA)),
    Measure.map_apply_of_aemeasurable hf hA]
  refine measure_congr ?_
  filter_upwards [hP] with ω hω
  exact ask_iff hr hb hl hω.1 hω.2

theorem Lasting.admissible (hA : Lasting A) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → AxisZ} (hf : AEMeasurable f P) (hr : Extraction read)
    (hb : 0 < b) (hm : MeasurableSet A)
    (hl : (Region.mk u (u+b) (siteWindow y W)).Local (fun X => X ∈ A))
    (hP : ∀ᵐ ω ∂P, RegularAxis (f ω) ∧ QuietEnds u b (f ω))
    (hM : (P.map f).map (read (strip b y W) (u,0)) = localLaw (P.map f) read (strip b y W))
    (h₀ : 0 < P.map f A) : Admissible (P.map f) read (ask u b y W A) :=
  ⟨hb,ask_meas hm,hA.increasing,by rwa [ask_mass hf hr hb hm hl hP hM]⟩

end TetrominoDeposition.Shells.Lines
