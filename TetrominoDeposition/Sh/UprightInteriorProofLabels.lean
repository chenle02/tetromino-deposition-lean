/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. A countable
choice of band vertices and rational capacities from the bar readers. Adapted from Shells,
Interior.BandChoice, Interior.BandLabels, Interior.BandRead, Interior.BandData,
Interior.BandCells.
-/
module

public import TetrominoDeposition.Sh.UprightInteriorProofModel
public import TetrominoDeposition.Sh.UprightInteriorProofTables

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior.BarIn

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

section BandChoice

variable {X : AxisZ} {J : Set ℤ} {c : Layer} {i : ℤ} {a b v d : ℝ}

lemma box_finite (hs : FiniteSearch X) (hx : Cutting X) (hj : J.Finite) :
    {p | BoxCrossing v a b d J X p}.Finite := by
  apply (hj.biUnion (fun i _ => hs none (before a) (after b) i)).subset
  intro p hp
  have h := hp.1.1
  have hi := hp.2 _ ⟨h.1.1,le_rfl,h.1.2.2.1⟩
  rw [← Diameter.splice_start hx h.1] at hi
  exact mem_iUnion₂.mpr ⟨_,hi,h,rfl⟩

lemma stamp_choice (h : Vertex a b J X c i) (hab : a < b) (hs : FiniteSearch X)
    (hx : Cutting X) (hj : J.Finite) (v d : ℝ) :
    ∃ r : Stamp, ProbeIn a b (stamp a b r) ∧
      ∀ p, BoxCrossing v a b d J X p → p.site (stamp a b r) = p.site c := by
  let times (p : History) := (fun u => time u.post) '' {u | u ∈ p.steps}
  have hf (p : History) : (times p).Finite := (List.finite_toSet p.steps).image _
  obtain ⟨r,hr,he⟩ := stamp_exists h hab
    ((box_finite (v := v) (a := a) (b := b) (d := d) hs hx hj).biUnion
      (fun p _ => hf p))
  refine ⟨r,hr,fun p hp => ?_⟩
  unfold History.site
  congr 2
  apply stamp_steps
  intro u hu
  obtain ⟨_,_,_,_,hs'⟩ := hp.1.1.1.2.2.2.2.1 u hu
  obtain ⟨t,_,_,_,ht,_⟩ := Diameter.splice_required.mp hs'
  rw [ht]
  exact he t (mem_iUnion₂.mpr ⟨p,hp,u,hu,congrArg time ht⟩)

end BandChoice

section BandLabels

def LabelCovers (l : Label) (a b v d : ℝ) (J : Set ℤ) (X : AxisZ) : Prop :=
  ∀ p, BoxCrossing v a b d J X p → l.Collects a b p

end BandLabels

section BandRead

open Graphical (test_forall test_imp)

variable {a b v d : ℝ} {J : Set ℤ} {X Y : AxisZ} {p : History} {k : ℕ}

lemma label_exists (h : Light a b v d J X k) (hab : a < b) (hs : FiniteSearch X)
    (hx : Cutting X) (hj : J.Finite) :
    ∃ l : Label, l.Fits a b J k ∧ LabelCovers l a b v d J X := by
  obtain ⟨n,c,i,w,hc,hw,hp⟩ := h
  choose r hr he using fun j => stamp_choice (hc j).1 hab hs hx hj v d
  obtain ⟨q,hq,hk⟩ := round_weights w hw
  let l : Label := ⟨n,fun j => (r j,i j,q j)⟩
  refine ⟨l,⟨fun j => ⟨hr j,(hc j).1.1,(hc j).2.trans (hq j)⟩,hk⟩,fun p h => ?_⟩
  refine (hp p h).trans (Finset.sum_le_sum fun j _ => ?_)
  change _ ≤ if p.site (stamp a b (r j)) = i j then (q j:ℝ) else 0
  rw [he j p h]
  split
  · exact hq j
  · exact le_rfl

lemma box_persist (h : BoxCrossing v a b d J X p)
    (hs : ∀ t ∈ Icc a b, ∀ z : Cell.Tag, z.1 ∈ (univ : Set ℤ) →
      (Launch X t z ↔ Launch Y t z)) :
    BoxCrossing v a b d J Y p :=
  ⟨⟨Diameter.splice_persist h.1.1 (fun _ hl hr _ => hs _ ⟨time_mono hl,time_mono hr⟩ _ trivial),
    h.1.2⟩,h.2⟩

lemma label_reads (l : Label) (a b v d : ℝ) (J : Set ℤ) :
    ∃ A, Reads (LabelCovers l a b v d J) A ∧ LocalSet a b A := by
  let A := {X | ∀ j, X ∈ BarBand.boxSet v a b d J j → l.Collects a b (scriptBand a b j X)}
  have hm : MeasurableSet A := by
    refine test_forall fun j => test_imp (BarBand.boxSet_meas _ _ _ _ _ _) ?_
    let f (x : Fin l.1 → ℤ) := ∑ j, if x j = l.pos j then l.wt j else 0
    let g (X : AxisZ) (m : Fin l.1) := (scriptBand a b j X).site (l.cut a b m)
    have hg : Measurable g := Measurable.of_eval fun m =>
      read_site (before a) (after b) j (layer_const (l.cut a b m))
    exact measurableSet_le measurable_const ((measurable_of_countable f).comp hg)
  have he (X) (hX : RegularAxis X) : X ∈ A ↔ LabelCovers l a b v d J X := by
    refine ⟨fun h p hp => ?_,fun h j hj => h _ (BarBand.boxSet_sound hX hj)⟩
    obtain ⟨j,hj,rfl⟩ := (BarBand.boxCrossing_iff hX).mp hp
    exact h j hj
  refine ⟨A,⟨hm,he⟩,hm,fun X Y hX hY hs => propext ?_⟩
  change X ∈ A ↔ Y ∈ A
  rw [he X hX,he Y hY]
  exact ⟨fun h p hp => h p (box_persist hp fun _ ht _ hz => (hs _ ht _ hz).symm),
    fun h p hp => h p (box_persist hp hs)⟩

end BandRead

section BandData

def Match (a b v d : ℝ) (f g : Layer → Layer) (J : Set ℤ) (k : ℕ)
    (u : BandData) (X : AxisZ) : Prop :=
  u.1.Fits a b J k ∧ LabelCovers u.1 a b v d J X ∧
    ∀ j, let c := u.1.cut a b j
         outerTable (f c) (g c) J X (u.2 j)

variable {s t a b : ℝ} {f g : Layer → Layer} {J : Set ℤ} {k : ℕ}

lemma wingData (h : Wing s t a b f g) (J : Set ℤ) (v d : ℝ) (k : ℕ) (u : BandData) :
    ∃ E, LocalSet s t E ∧ Reads (Match a b v d f g J k u) E := by
  by_cases hf : u.1.Fits a b J k
  · obtain ⟨A,ha,hA⟩ := label_reads u.1 a b v d J
    choose B hb ht using fun j =>
      outer_cells (h.extent _ (hf.1 j).1).1 (h.extent _ (hf.1 j).1).2 J
    let E := A ∩ ⋂ j, B j (u.2 j)
    have hm : MeasurableSet E :=
      ha.1.inter (MeasurableSet.iInter fun j => ((hb j).1 _).1)
    refine ⟨E,⟨hm,?_⟩,hm,?_⟩
    · intro X Y hX hY he
      have h₁ : (X ∈ A) = (Y ∈ A) :=
        hA.2 X Y hX hY fun r hr z _ =>
          he r ⟨h.left.trans hr.1,hr.2.trans h.right⟩ z trivial
      have h₂ (j) : (X ∈ B j (u.2 j)) = (Y ∈ B j (u.2 j)) :=
        ((hb j).1 _).2 X Y hX hY he
      change (X ∈ E) = (Y ∈ E)
      simp only [E,mem_inter_iff,mem_iInter,h₁,h₂]
    · intro X hX
      simp only [E,mem_inter_iff,mem_iInter,ha.2 X hX,fun j => (ht j (u.2 j)).2 X hX,
        Match,hf,true_and]
  · exact ⟨∅,⟨MeasurableSet.empty,fun _ _ _ _ _ => rfl⟩,
      MeasurableSet.empty,fun _ _ => iff_of_false id (fun h => hf h.1)⟩

end BandData

section BandCells

variable {s t a b : ℝ} {f g : Layer → Layer} {J : Set ℤ}

lemma wingCells (h : Wing s t a b f g) (hj : J.Finite) (v d : ℝ) (k : ℕ) :
    ∃ A : BandData → Set AxisZ, Cells s t A ∧
      (∀ X, RegularAxis X → ∀ u, X ∈ A u → Match a b v d f g J k u X) ∧
      (∀ X, RegularAxis X → Cutting X → FiniteSearch X → Light a b v d J X k →
        ∃ u, X ∈ A u) := by
  choose E he hr using wingData h J v d k
  obtain ⟨A,ha,hsub,hall⟩ := cells_choose E he
  refine ⟨A,ha,fun X hx u hu => ((hr u).2 X hx).mp (hsub _ hu),?_⟩
  intro X hx hc hs hl
  obtain ⟨l,hf,hc'⟩ := label_exists hl h.order hs hc hj
  choose U hU using fun j =>
    outer_exists (a := f (l.cut a b j)) (b := g (l.cut a b j)) hs hj
  exact hall X ⟨⟨l,U⟩,((hr _).2 X hx).mpr ⟨hf,hc',hU⟩⟩

end BandCells

end TetrominoDeposition.Shells.Interior.BarIn
