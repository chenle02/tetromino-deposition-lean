/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. Use the exterior
tables, bound the spread and force common sites on short slices. Adapted from Shells,
Interior.CylTest, Interior.CylWide, Interior.CylTogether, Interior.CylChance.
-/
module

public import TetrominoDeposition.Sh.UprightInteriorProofLedger
public import TetrominoDeposition.Sh.UprightInteriorProofControl

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior.BarIn

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

section CylTest

/-- A single deterministic piece, tested against all offers from
one fixed pair of exterior reward tables. -/
def localSpread (s l b h : ℝ) (f : Price) (X : AxisZ) : Prop :=
  ∃ p q, Contender (slab s l X) f b p ∧ Contender (slab s l X) f b q ∧
    ¬ p.Close q none h

def PriceBound (μ : Measure AxisZ) (s l y w b h δ : ℝ) : Prop :=
  ∀ (m : ℕ) (e : Fin m → ℤ × ℤ),
    (∀ i, (e i).1 ∈ siteWindow y w ∧ (e i).2 ∈ siteWindow y w) →
      Uniform μ δ (Wide s l b h (.pairs e))

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)
  {m : ℕ} {y w s l b h δ : ℝ}

lemma local_spread (hs : PriceBound D.μ s l y w b h δ) (U V : CylTable)
    (e : Fin m → ℤ × ℤ) (r : Fin m → ℝ) :
    ∃ E, LocalSet s (s+l) E ∧ D.μ.real E ≤ δ ∧
      Reads (localSpread s l b h (cylOffers e r (siteWindow y w) U V)) E := by
  obtain ⟨n,e',r',hfit,he⟩ := cyl_offers_list e r (siteWindow y w) U V
  obtain ⟨E,hE,hL⟩ := local_wide s l b h (.pairs e') r'
  refine ⟨E,hL,uniform_reads D (hs n e' hfit) hE,hE.1,?_⟩
  intro X hX
  rw [hE.2 X hX,he]
  constructor
  · rintro ⟨c,p,q,hp,hq,h₁,h₂,hw⟩
    exact ⟨p,q,hp,hq,fun hh => hw.not_ge (hh c h₁ h₂)⟩
  rintro ⟨p,q,hp,hq,hh⟩
  unfold History.Close at hh
  push Not at hh
  obtain ⟨c,h₁,h₂,hw⟩ := hh
  exact ⟨c,p,q,hp,hq,h₁,h₂,hw⟩

end CylTest

section CylWide

def TooWide {m : ℕ} (a T y W w b s l h : ℝ) (e : Fin m → ℤ × ℤ)
    (r : Fin m → ℝ) (X : AxisZ) : Prop :=
  ExitPiece s l y W w X ∧
    ∃ p q, Retained a T y W w b e r X p ∧ Retained a T y W w b e r X q ∧
      ¬ (cylPiece s l p).Close (cylPiece s l q) none h

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)
  {m : ℕ} {a T y W w s l b b' h δ : ℝ}

/-- The only conditioning is on the two exterior tables. The inclusion
of tested paths is used on the connection event, after the probability
bound on the priced problem. -/
lemma cyl_wide (hext : ExteriorTest D.μ) (hs : Slice a T s l)
    (hd : 0 ≤ δ) (hb : b ≤ b') (hp : PriceBound D.μ s l y w b' h δ)
    (e : Fin m → ℤ × ℤ) (r : Fin m → ℝ) :
    D.law.real {ω | TooWide a T y W w b s l h e r (D.read ω)} ≤ δ := by
  obtain ⟨L,hL,hU⟩ := table_cells (a := before a) (b := before s)
    (show a-1 ≤ a by linarith) (le_refl s) (siteWindow y W)
  obtain ⟨R,hR,hV⟩ := table_cells (a := after (s+l)) (b := after (a+T))
    (le_refl (s+l)) (show a+T ≤ a+T+1 by linarith) (siteWindow y W)
  choose E hE using fun U V => local_spread D hp U V e r
  have hA := hext (by linarith [hs.left] : a-1 < s)
    (by linarith [hs.pos] : s < s+l) (by linarith [hs.right] : s+l < a+T+1)
    hd L R E hL hR (fun i j => ⟨(hE i j).1,(hE i j).2.1⟩)
  have hm : MeasurableSet (⋃ i, ⋃ j, L i ∩ R j ∩ E i j) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
      (((hL.1 i).1).inter (hR.1 j).1).inter (hE i j).1.1
  rw [D.transport hm] at hA
  refine le_trans ?_ hA
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [D.support] with ω hω hf
  obtain ⟨he,p,q,ha,hc,hw⟩ := hf
  obtain ⟨U,V,h⟩ := cyl_ledger hs (D.cut _ hω.1) hω.2 he
  refine mem_iUnion.mpr ⟨U,mem_iUnion.mpr ⟨V,
    ⟨((hU U).2 _ hω.1).mpr h.firstTable,((hV V).2 _ hω.1).mpr h.lastTable⟩,
    ((hE U V).2.2.2 _ hω.1).mpr ⟨_,_,?_,?_,hw⟩⟩⟩
  · obtain ⟨d,ha',hd'⟩ := h.retain ha
    exact ⟨d,ha',hd'.trans hb⟩
  obtain ⟨d,hc',hd'⟩ := h.retain hc
  exact ⟨d,hc',hd'.trans hb⟩

end CylWide

section CylTogether

variable {m : ℕ} {n : ℕ} {a T y W w s l b h β H : ℝ} {X : AxisZ}
  {e : Fin m → ℤ × ℤ} {r : Fin m → ℝ}

def Together (a T y W w b s l h : ℝ) (e : Fin m → ℤ × ℤ)
    (r : Fin m → ℝ) (X : AxisZ) : Prop :=
  ∀ p q, Retained a T y W w b e r X p → Retained a T y W w b e r X q →
    (cylPiece s l p).Close (cylPiece s l q) none h ∧
    ¬ (cylPiece s l p).Apart (cylPiece s l q) none

lemma cyl_together (hc : Cutting X) (hl : 0 < l) (hn : n*l = T) (hn' : 0 < n)
    (hb : 2*l < β*T) (hh : h ≤ H)
    (he : ∀ i : Fin n, Together a T y W w b (edge a l i) l h e r X) :
    ¬ Fail a T y W w b H (β*T) e r X := by
  rintro ⟨p,q,hp,hq,hf⟩
  have hs := cyl_slab hp
  have ht := cyl_slab hq
  apply hf
  constructor
  · intro c hu _
    obtain ⟨h₁,h₂,h₃⟩ := (slab_on hs).mp hu
    obtain ⟨i,hi⟩ := cyl_edge hn hn' (t := time c) (a := a) ⟨time_mono h₂,time_mono h₃⟩
    have hv := cyl_edge_layer h₁ hi
    have hd := edge_slice a hl hn i
    have hw := ((he i p q hp hq).1 c ⟨h₁,hv⟩ ⟨h₁,hv⟩).trans hh
    rwa [hd.site hc hs hv,hd.site hc ht hv] at hw
  intro x z hx hz hg
  obtain ⟨i,hi,hj⟩ := edge_meets hl hn hb hx hz hg
  have hd := edge_slice a hl hn i
  have hm := (he i p q hp hq).2
  unfold History.Apart at hm
  push Not at hm
  obtain ⟨c,h₁,h₂,h₃⟩ := hm
  have hv : c ∈ Icc (before (edge a l i)) (after (edge a l i+l)) := h₁.2
  refine ⟨c,⟨hi.trans_le (time_mono hv.1),(time_mono hv.2).trans_lt hj⟩,
    cyl_on hd hs h₁,cyl_on hd ht h₂,?_⟩
  rwa [hd.site hc hs hv,hd.site hc ht hv] at h₃

end CylTogether

section CylChance

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)
  {m : ℕ} {a T y W w s l b b' h δ K R : ℝ}

def SliceFail (a T y W w b s l h : ℝ) (e : Fin m → ℤ × ℤ)
    (r : Fin m → ℝ) (X : AxisZ) : Prop :=
  ExitPiece s l y W w X ∧ ¬ Together a T y W w b s l h e r X

lemma cyl_chance (hext : ExteriorTest D.μ) (hs : Slice a T s l)
    (hw : w ≤ K*D.W l) (hb : b ≤ D.B l) (hd : 0 ≤ δ) (hb' : b ≤ b')
    (hp : PriceBound D.μ s l y w b' h δ)
    (hc : D.law.real {ω | Costly D.S D.v s l y K R (D.read ω)} ≤ δ)
    (hf : ∃ E, Reads (ClosePair D.v s l y (max K R*D.W l) (max K R*D.B l) h) E ∧
      D.μ.real E ≤ δ) (e : Fin m → ℤ × ℤ) (r : Fin m → ℝ) :
    D.law.real {ω | SliceFail a T y W w b s l h e r (D.read ω)} ≤ 3*δ := by
  obtain ⟨E,hE,hδ⟩ := hf
  rw [D.transport hE.1] at hδ
  let U := {ω | TooWide a T y W w b s l h e r (D.read ω)}
  let V := {ω | Costly D.S D.v s l y K R (D.read ω)}
  let Z := {ω | D.read ω ∈ E}
  have h₁ : D.law.real U ≤ δ := cyl_wide D hext hs hd hb' hp e r
  have h₂ : D.law.real (U ∪ V ∪ Z) ≤ 3*δ := by
    refine (measureReal_union_le _ _).trans
      ((add_le_add ((measureReal_union_le _ _).trans (add_le_add h₁ hc)) hδ).trans_eq ?_)
    ring
  refine le_trans ?_ h₂
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [D.support] with ω hω h'
  obtain ⟨he,hn⟩ := h'
  by_cases hu : ω ∈ U
  · exact .inl (.inl hu)
  by_cases hv : ω ∈ V
  · exact .inl (.inr hv)
  right
  apply (hE.2 _ hω.1).mpr
  by_contra hh
  apply hn
  intro p q ht hr
  have hclose : (cylPiece s l p).Close (cylPiece s l q) none h :=
    Classical.byContradiction fun hx => hu ⟨he,p,q,ht,hr,hx⟩
  have hcheap {p : History} (ht' : Retained a T y W w b e r (D.read ω) p) :=
    cyl_cheap (R := R) (v := D.v) (power_width_pos D.physical hs.pos)
      (D.physical.pos l hs.pos) hw hb hs (D.cut _ hω.1) hω.2 he hv ht'
  obtain ⟨hp₁,hp₂,hp₃⟩ := hcheap ht
  obtain ⟨hq₁,hq₂,hq₃⟩ := hcheap hr
  exact ⟨hclose,fun hdis => hh ⟨_,_,hp₁,hp₂,hp₃,hq₁,hq₂,hq₃,hdis,hclose⟩⟩

end CylChance

end TetrominoDeposition.Shells.Interior.BarIn
