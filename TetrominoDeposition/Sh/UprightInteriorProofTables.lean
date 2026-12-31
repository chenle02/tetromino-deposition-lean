/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. Exterior tables
use integer bar rewards. Each offer pays both entries in quarters. Adapted from Shells,
Interior.CylRead, Interior.CylTables, Interior.BandTable, Interior.CylOffers,
Interior.CylCompete.
-/
module

public import TetrominoDeposition.Sh.UprightInteriorProofObserve
public import TetrominoDeposition.Sh.UprightInteriorProofSplice

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior.BarIn

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

section CylRead

variable {Ω : Type} [MeasurableSpace Ω] {Y : Ω → AxisZ}

lemma cyl_visible (hY : Measurable Y) {a b : Layer} {J : Set ℤ} {E : Ω → History → Prop}
    (h : ∀ p, ObservedBar Y p → Visible Y (fun w => E w (p w))) :
    Visible Y (fun w => ∃ p, InBand a b J (Y w) p ∧ E w p) := by
  have H : Visible Y (fun w => ∃ p, p.Across (Y w) none a b ∧
      Probed a b J (Y w) p ∧ E w p) :=
    seePath hY fun p hp => (cyl_probed hY hp.toObserved a b J).and (h p hp)
  refine H.congr fun w hw => ⟨?_,?_⟩
  · rintro ⟨p,hp,hc,he⟩
    exact ⟨p,⟨hp,(cyl_confines_iff hw hp).mpr hc⟩,he⟩
  rintro ⟨p,⟨hp,hc⟩,he⟩
  exact ⟨p,hp,(cyl_confines_iff hw hp).mp hc,he⟩

end CylRead

section CylTables

/-- Store every attainable triple of two sites and a raw bar payment. -/
def tableAt (a b : Layer) (J : Set ℤ) (X : AxisZ) (U : CylTable) : Prop :=
  ∀ z, z ∈ U ↔ ∃ p, InBand a b J X p ∧ (p.start,p.finish,p.barNum) = z

variable {X Y : AxisZ} {a b : Layer} {J : Set ℤ}

lemma table_exists (hc : Cutting X) (hf : FiniteSearch X) (hj : J.Finite) :
    ∃ U, tableAt a b J X U := by
  let Z := {z | ∃ p, InBand a b J X p ∧ (p.start,p.finish,p.barNum) = z}
  have hz : Z.Finite := by
    have he := hj.biUnion (fun i _ => (hf none a b i).image
      (fun p => (p.start,p.finish,p.barNum)))
    refine he.subset ?_
    rintro _ ⟨p,hp,rfl⟩
    have hi := hp.2 p.first ⟨hp.1.1.1,le_rfl,hp.1.1.2.2.1⟩
    rw [← splice_start hc hp.1.1] at hi
    exact mem_iUnion.mpr ⟨p.start,mem_iUnion.mpr ⟨hi,p,⟨hp.1,rfl⟩,rfl⟩⟩
  exact ⟨hz.toFinset,fun _ => hz.mem_toFinset⟩

lemma table_reads (a b : Layer) (J : Set ℤ) (U : CylTable) :
    ∃ E, Reads (fun X => tableAt a b J X U) E := by
  have he : Visible id (fun X : AxisZ => tableAt a b J X U) := by
    apply Visible.all
    intro z
    have h₀ : Visible id (fun _ : AxisZ => z ∈ U) := Visible.const _
    have h₁ : Visible id (fun X : AxisZ =>
        ∃ p, InBand a b J X p ∧ (p.start,p.finish,p.barNum) = z) := by
      apply cyl_visible measurable_id
      intro p hp
      have hr : Measurable (fun w => (p w).barNum) := hp.raw
      exact Visible.of_meas (measurableSet_eq_fun
        (hp.start.prodMk (hp.finish.prodMk hr)) measurable_const)
    exact ((h₀.imp h₁).and (h₁.imp h₀)).congr fun _ _ => iff_iff_implies_and_implies.symm
  obtain ⟨E,hm,hr⟩ := he
  exact ⟨E,hm,hr⟩

lemma table_cells {s t : ℝ} (hl : s ≤ time a) (hr : time b ≤ t)
    (J : Set ℤ) :
    ∃ A, Cells s t A ∧ ∀ U : CylTable, Reads (fun X => tableAt a b J X U) (A U) := by
  choose A hA using table_reads a b J
  refine ⟨A,⟨fun U => ⟨(hA U).1,?_⟩,?_⟩,hA⟩
  · intro X Y hX hY he
    apply propext
    change X ∈ A U ↔ Y ∈ A U
    rw [(hA U).2 X hX,(hA U).2 Y hY]
    have hh : InBand a b J X = InBand a b J Y := by
      funext p
      apply propext
      constructor
      · rintro ⟨hp,hc⟩
        exact ⟨cyl_persist hp hc (fun u hu z _ =>
          he u ⟨hl.trans hu.1,hu.2.trans hr⟩ z trivial),hc⟩
      rintro ⟨hp,hc⟩
      exact ⟨cyl_persist hp hc (fun u hu z _ =>
        (he u ⟨hl.trans hu.1,hu.2.trans hr⟩ z trivial).symm),hc⟩
    simp only [tableAt,hh]
  intro X hX i j hi hj
  exact Finset.ext fun z => (((hA i).2 X hX).mp hi z).trans (((hA j).2 X hX).mp hj z).symm

end CylTables

section BandTable

/-- All possible rewards for each start in the window. Only the
starting site is restricted, with no constraint along the segment. -/
def outerTable (a b : Layer) (J : Set ℤ) (X : AxisZ) (U : CylTable) : Prop :=
  ∀ z, z ∈ U ↔ ∃ p : History, p.Across X none a b ∧ p.start ∈ J ∧
    (p.start,p.finish,p.barNum) = z

variable {a b : Layer} {J : Set ℤ} {X : AxisZ}

lemma outer_exists (hf : FiniteSearch X) (hj : J.Finite) :
    ∃ U, outerTable a b J X U := by
  let Z := {z | ∃ p : History, p.Across X none a b ∧ p.start ∈ J ∧
    (p.start,p.finish,p.barNum) = z}
  have hz : Z.Finite := by
    refine (hj.biUnion fun i _ => (hf none a b i).image
      (fun p => (p.start,p.finish,p.barNum))).subset ?_
    rintro _ ⟨p,hp,hi,rfl⟩
    exact mem_iUnion₂.mpr ⟨_,hi,p,⟨hp,rfl⟩,rfl⟩
  exact ⟨hz.toFinset,fun _ => hz.mem_toFinset⟩

lemma outer_reads (a b : Layer) (J : Set ℤ) (U : CylTable) :
    ∃ E, Reads (fun X => outerTable a b J X U) E := by
  have he : Visible id (fun X : AxisZ => outerTable a b J X U) := by
    refine Visible.all fun z => ?_
    have h₀ : Visible id (fun _ : AxisZ => z ∈ U) := Visible.const _
    have h₁ : Visible id (fun X : AxisZ =>
        ∃ p : History, p.Across X none a b ∧ p.start ∈ J ∧
          (p.start,p.finish,p.barNum) = z) := by
      refine seePath measurable_id fun p hp => ?_
      have hr : Measurable (fun w => (p w).barNum) := hp.raw
      exact Visible.of_meas (((Set.to_countable J).measurableSet.preimage hp.start).inter
        (measurableSet_eq_fun (hp.start.prodMk (hp.finish.prodMk hr)) measurable_const))
    exact ((h₀.imp h₁).and (h₁.imp h₀)).congr fun _ _ => iff_iff_implies_and_implies.symm
  obtain ⟨E,hm,hr⟩ := he
  exact ⟨E,hm,hr⟩

lemma outer_cells {s t : ℝ} (hl : s ≤ time a) (hr : time b ≤ t) (J : Set ℤ) :
    ∃ A, Cells s t A ∧ ∀ U : CylTable, Reads (fun X => outerTable a b J X U) (A U) := by
  choose A hA using outer_reads a b J
  refine ⟨A,⟨fun U => ⟨(hA U).1,?_⟩,?_⟩,hA⟩
  · intro X Y hX hY he
    apply propext
    change X ∈ A U ↔ Y ∈ A U
    rw [(hA U).2 X hX,(hA U).2 Y hY]
    have hh (p : History) : p.Across X none a b ↔ p.Across Y none a b := by
      have e (u) (h₁ : a ≤ before u) (h₂ : after u ≤ b) (z : Cell.Tag) :=
        he u ⟨hl.trans (time_mono h₁),(time_mono h₂).trans hr⟩ z trivial
      exact ⟨fun hp => splice_persist hp fun _ h₁ h₂ _ => e _ h₁ h₂ _,
        fun hp => splice_persist hp fun _ h₁ h₂ _ => (e _ h₁ h₂ _).symm⟩
    simp only [outerTable,hh]
  intro X hX i j hi hj
  exact Finset.ext fun z => (((hA i).2 X hX).mp hi z).trans (((hA j).2 X hX).mp hj z).symm

end BandTable

section CylOffers

variable {m : ℕ}

/-- A common index selects the original price and both original
endpoints. The two exterior rewards are charged just once. -/
def cylOffers (ends : Fin m → ℤ × ℤ) (r : Fin m → ℝ) (J : Set ℤ)
    (U V : CylTable) : Price :=
  fun x y s => x ∈ J ∧ y ∈ J ∧ ∃ (i : Fin m) (p q : ℤ),
    ((ends i).1,x,p) ∈ U ∧ (y,(ends i).2,q) ∈ V ∧ s = r i + (p:ℝ)/4 + (q:ℝ)/4

lemma cyl_offers_list (ends : Fin m → ℤ × ℤ) (r : Fin m → ℝ)
    (J : Set ℤ) (U V : CylTable) :
    ∃ (n : ℕ) (e : Fin n → ℤ × ℤ) (s : Fin n → ℝ),
      (∀ i, (e i).1 ∈ J ∧ (e i).2 ∈ J) ∧ cylOffers ends r J U V = Pairs e s := by
  classical
  let A := {w : Fin m × U × V // (w.2.1.val).1 = (ends w.1).1 ∧
    (w.2.2.val).2.1 = (ends w.1).2 ∧ (w.2.1.val).2.1 ∈ J ∧ (w.2.2.val).1 ∈ J}
  let f := Fintype.equivFin A
  let g (w : A) := (w.val.2.1.val.2.1,w.val.2.2.val.1)
  let s (w : A) := r w.val.1 + (w.val.2.1.val.2.2 : ℝ)/4 + (w.val.2.2.val.2.2 : ℝ)/4
  refine ⟨_,g ∘ f.symm,s ∘ f.symm,fun i => (f.symm i).property.2.2,?_⟩
  funext x y u
  apply propext
  constructor
  · rintro ⟨hx,hy,i,p,q,hp,hq,rfl⟩
    let w : A := ⟨(i,⟨(_,_,_),hp⟩,⟨(_,_,_),hq⟩),rfl,rfl,hx,hy⟩
    exact ⟨f w,by rw [comp_apply,Equiv.symm_apply_apply],
      by rw [comp_apply,Equiv.symm_apply_apply]⟩
  rintro ⟨i,he,hv⟩
  have ht (w : A) : cylOffers ends r J U V (g w).1 (g w).2 (s w) := by
    rcases w with ⟨⟨i,⟨⟨a,b,p⟩,hp⟩,⟨⟨c,d,q⟩,hq⟩⟩,ha,hd,hb,hc⟩
    change a = (ends i).1 at ha
    change d = (ends i).2 at hd
    subst a d
    exact ⟨hb,hc,i,p,q,hp,hq,rfl⟩
  dsimp only [comp_apply] at he hv
  have hh := ht (f.symm i)
  rw [he,hv] at hh
  exact hh

end CylOffers

section CylCompete

variable {m : ℕ} {a l b : ℝ} {X : AxisZ} {p : History}

lemma cyl_compete (hf : FiniteSearch X) {f : Price}
    (hl : ∃ (n : ℕ) (e : Fin n → ℤ × ℤ) (r : Fin n → ℝ), f = Pairs e r)
    {s : ℝ} (hp : Scores (slab a l X) f p s)
    (hc : ∀ q u, Scores (slab a l X) f q u → u ≤ s+b) :
    Contender (slab a l X) f b p := by
  obtain ⟨n,e,r,rfl⟩ := hl
  have hs : {z | ∃ q, Scores (slab a l X) (Pairs e r) q z}.Finite := by
    have H := Set.finite_iUnion fun i : Fin n =>
      (hf none (before a) (after (a+l)) (e i).1).image (fun q => r i + q.barPay)
    apply H.subset
    rintro z ⟨q,hq,w,⟨i,hi,rfl⟩,rfl⟩
    exact mem_iUnion.mpr ⟨i,q,⟨hq,(congrArg Prod.fst hi).symm⟩,rfl⟩
  obtain ⟨z,hz,hm⟩ := hs.toFinset.exists_max_image id ⟨s,hs.mem_toFinset.mpr ⟨p,hp⟩⟩
  have ha := hs.mem_toFinset.mp hz
  have hz' : Maximum (slab a l X) (Pairs e r) ↑z :=
    maximum_iff.mpr ⟨ha,fun q u hq => hm u (hs.mem_toFinset.mpr ⟨q,hq⟩)⟩
  obtain ⟨q,hq⟩ := ha
  exact (contender_at hz').mpr ⟨s,hp,by linarith only [hc _ _ hq]⟩

lemma cyl_own (hf : FiniteSearch X) {f : Price} {y w : ℝ}
    (hp : Contender (slab a l X) f b p)
    (hi : p.start ∈ siteWindow y w) (hj : p.finish ∈ siteWindow y w) :
    Own a l y w b X p := by
  obtain ⟨_,⟨z,s,hz,⟨hs,r,hr,rfl⟩,rfl⟩,hb⟩ := hp
  let e : Fin 1 → ℤ × ℤ := fun _ => (p.start,p.finish)
  have ho : Scores (slab a l X) (Pairs e (fun _ => 0)) p (0+p.barPay : ℝ) :=
    ⟨hs,0,⟨0,rfl,rfl⟩,rfl⟩
  refine ⟨hi,hj,cyl_compete hf ⟨_,e,_,rfl⟩ ho ?_⟩
  rintro q _ ⟨hq,u,⟨i,he,rfl⟩,rfl⟩
  have hs' : Scores (slab a l X) f q (r+q.barPay) := by
    refine ⟨hq,r,?_,rfl⟩
    rwa [← show p.start = q.start from congrArg Prod.fst he,
      ← show p.finish = q.finish from congrArg Prod.snd he]
  linarith only [hb,(maximum_iff.mp hz).2 _ _ hs']

end CylCompete

end TetrominoDeposition.Shells.Interior.BarIn
