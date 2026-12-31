/-
Le Chen. The traced observation decreases under insertions away from the trace. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.StayChosen
public import TetrominoDeposition.Shells.Selected.InspectTrace
public import TetrominoDeposition.Shells.Selected.TraceStrip

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Cell (AxisZ Tag RecordZ ClockField storeField stored clocksOf insertAt)
open Graphical (Time Counts)
variable {n : ℕ} {D : Fin n → Finset ℤ} {a t L u : ℝ} {z : Tag}
  {X Y : AxisZ} {x y f : RecordZ} {Z : ClockField} {E B : Set AxisZ}

variable {m : ℕ} {site : Fin m → ℤ} {r : Fin m → ℝ} {right : Bool} {T : ℝ}
  {A : Set AxisZ}

def Decreases (a L : ℝ) (D : Fin n → Finset ℤ) (B : Set AxisZ) : Prop :=
  ∀ X Y : AxisZ, RegularAxis X → RegularAxis Y → ∀ u : ℝ, ∀ z : Tag,
    (∀ w, ¬ Launch X u w) →
    (∀ s w, Launch Y s w ↔ Launch X s w ∨ (s = u ∧ w = z ∧ OffTrace a L D u z.1)) →
    Y ∈ B → X ∈ B

def Rises (E : Set AxisZ) : Prop :=
  ∀ X Y : AxisZ, RegularAxis X → RegularAxis Y → ∀ u : ℝ, ∀ z : Tag,
    (∀ w, ¬ Launch X u w) →
    (∀ s w, Launch Y s w ↔ Launch X s w ∨ (s = u ∧ w = z)) →
    X ∈ E → Y ∈ E

lemma slab_agrees (he : ∀ s w, Launch Y s w ↔ Launch X s w) :
    slab a t X = slab a t Y := by
  funext p
  exact propext ⟨fun hp => Diameter.splice_persist hp (fun s _ _ _ => (he s _).symm),
    fun hp => Diameter.splice_persist hp (fun s _ _ _ => he s _)⟩

lemma trace_decreases (cut : ∀ X, RegularAxis X → Cutting X)
    (hL : 0 ≤ L) (ht : (n:ℝ)*L = t) (hA : Observed T a t site r right A)
    (hB : Reads (Draw T a L site r right D) B) : Decreases a L D (A ∩ B) := by
  intro X Y hX hY u z hq he hy
  obtain ⟨p,hp,hd⟩ := (hB.2 Y hY).mp hy.2
  have hi (h : OffTrace a L D u z.1) : u ∈ Icc a (a+t) ∧ p.site (before u) ≠ z.1 := by
    obtain ⟨j,hj,hn⟩ := h
    have hb := strip_before hj
    have hh := trace_inside hL ht j hb.2
    refine ⟨⟨Prod.Lex.monotone_fst _ _ hh.1,Prod.Lex.monotone_fst _ _ hh.2⟩,fun hk => ?_⟩
    exact hn ((hd _ _).mpr ⟨_,hb,hk⟩)
  have hw : Chosen T site r right X p := by
    by_cases h : OffTrace a L D u z.1
    · have hn : ∀ s w, Launch Y s w ↔ Launch X s w ∨ (s = u ∧ w = z) := by
        simp only [he,h,and_true,implies_true]
      refine chosen_delete (cut X hX) (cut Y hY) hq hn hp
        (Diameter.splice_persist (chosen_slab hp) fun s _ _ e => ?_)
      rw [hn]
      refine or_iff_left ?_
      rintro ⟨rfl,hv⟩
      exact (hi h).2 (congrArg Prod.fst hv)
    · have hh : ∀ s w, Launch Y s w ↔ Launch X s w := by
        simp only [he,h,and_false,or_false,implies_true]
      unfold Chosen at hp ⊢
      rwa [slab_agrees hh]
  refine ⟨(hA.2 X Y hX hY p p hw hp ⟨rfl,?_⟩).mpr hy.1,(hB.2 X hX).mpr ⟨p,hw,hd⟩⟩
  intro s hs w
  rw [he]
  refine (or_iff_left ?_).symm
  rintro ⟨rfl,_,ho⟩
  exact hs (hi ho).1

end TetrominoDeposition.Shells.Selected
