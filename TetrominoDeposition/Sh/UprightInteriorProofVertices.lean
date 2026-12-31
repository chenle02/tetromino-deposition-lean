/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. An exterior pair
of vertices induces one finite list in the central slab. Adapted from Shells,
Interior.ThroughPrice, Interior.ThroughContender.
-/
module

public import TetrominoDeposition.Sh.UprightInteriorProofTables

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior.BarIn

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

section ThroughPrice

/-- One zero offer for the two vertices on the outer bands. The
induced central prices retain every feasible exterior reward. -/
def vertexPrice (i j : ℤ) (J : Set ℤ) (U V : CylTable) : Price :=
  cylOffers (m := 1) (fun _ => (i,j)) 0 J U V

lemma vertex_price_list (i j : ℤ) (J : Set ℤ) (U V : CylTable) :
    ∃ (n : ℕ) (ends : Fin n → ℤ × ℤ) (r : Fin n → ℝ),
      (∀ u, (ends u).1 ∈ J ∧ (ends u).2 ∈ J) ∧ vertexPrice i j J U V = Pairs ends r :=
  cyl_offers_list _ _ _ _ _

variable {a t y w b s l : ℝ} {X : AxisZ} {p q : History}
  {J : Set ℤ} {U V : CylTable} {c e : Layer}

lemma own_bound (hp : Own a t y w b X p) (hq : slab a t X q)
    (hi : q.start = p.start) (hj : q.finish = p.finish) :
    (q.barPay:ℝ) ≤ p.barPay + b := by
  obtain ⟨_,_,_,⟨z,_,hm,⟨_,_,⟨i,he,rfl⟩,rfl⟩,rfl⟩,hb⟩ := hp
  have hq' : Scores (slab a t X)
      (Pairs (m := 1) (fun _ => (p.start,p.finish)) (fun _ => 0)) q (0+q.barPay : ℝ) :=
    ⟨hq,_,⟨i,by rw [hi,hj],rfl⟩,rfl⟩
  linarith only [(maximum_iff.mp hm).2 _ _ hq',hb]

lemma vertex_join {z : ℝ} {i j : ℤ}
    (hc : Cutting X) (hu : outerTable c (before s) J X U)
    (hv : outerTable (after (s+l)) e J X V)
    (hq : Scores (slab s l X) (vertexPrice i j J U V) q z) :
    ∃ r : History, r.Across X none c e ∧ r.start = i ∧ r.finish = j ∧ (r.barPay:ℝ) = z := by
  obtain ⟨hq,_,⟨_,_,_,x,y,hx,hy,rfl⟩,rfl⟩ := hq
  obtain ⟨p,hp,_,he⟩ := (hu (i,q.start,x)).mp hx
  obtain ⟨r,hr,_,hf⟩ := (hv (q.finish,j,y)).mp hy
  simp only [Prod.mk.injEq] at he hf
  obtain ⟨w,hw,hi,hj,hg⟩ := splice_join hc hp hq hr he.2.1 hf.1.symm
  refine ⟨w,hw,hi.trans he.1,hj.trans hf.2.1,?_⟩
  simp only [hg,pay_eq,he.2.2,hf.2.2,Pi.zero_apply,zero_add]
  exact add_right_comm _ _ _

end ThroughPrice

section ThroughContender

variable {a t y w b s l : ℝ} {X : AxisZ} {p : History}
  {J : Set ℤ} {U V : CylTable} {c e : Layer}

lemma vertex_score (hc : Cutting X) (hp : p.Across X none c e)
    (hu : outerTable c (before s) J X U) (hv : outerTable (after (s+l)) e J X V)
    (hw : p.Within (before s) (after (s+l)))
    (hi : p.start ∈ J) (hj : p.site (before s) ∈ J) (hk : p.site (after (s+l)) ∈ J) :
    Scores (slab s l X) (vertexPrice p.start p.finish J U V)
      (p.restrict (before s) (after (s+l))) (p.barPay : ℝ) := by
  have hl : IsLayer none (before s) := .inl rfl
  have hr : IsLayer none (after (s+l)) := .inr (.inl rfl)
  obtain ⟨hp',ha,hb⟩ := splice_restrict hc hp.1 hl hr hw
  obtain ⟨hq,h₁,h₂,hr',h₃,h₄⟩ := splice_outer hc hp hl hr hw
  let q := p.restrict p.first (before s)
  let r := p.restrict (after (s+l)) p.last
  have hU : (p.start,p.site (before s),q.barNum) ∈ U :=
    (hu _).mpr ⟨q,hq,h₁.symm ▸ hi,Prod.ext h₁ (Prod.ext h₂ rfl)⟩
  have hV : (p.site (after (s+l)),p.finish,r.barNum) ∈ V :=
    (hv _).mpr ⟨r,hr',h₃.symm ▸ hk,Prod.ext h₃ (Prod.ext h₄ rfl)⟩
  refine ⟨hp',0 + (q.barPay:ℝ) + r.barPay,?_,?_⟩
  · rw [ha,hb]
    exact ⟨hj,hk,0,_,_,hU,hV,rfl⟩
  · rw [splice_reward hc hp.1 hl hr hw,zero_add]
    exact add_right_comm _ _ _

lemma vertex_contender (hc : Cutting X) (hf : FiniteSearch X)
    (hp : Own a t y w b X p)
    (hu : outerTable c (before s) J X U) (hv : outerTable (after (s+l)) e J X V)
    (hw : p.Within c e) (hi : IsLayer none c) (hj : IsLayer none e)
    (hk : (p.restrict c e).Within (before s) (after (s+l)))
    (hb : (p.restrict c e).Confined none J) :
    Contender (slab s l X) (vertexPrice (p.site c) (p.site e) J U V) b
      ((p.restrict c e).restrict (before s) (after (s+l))) := by
  have hs := contender_slab hp.2.2
  obtain ⟨hr,h₁,h₂⟩ := splice_restrict hc hs.1 hi hj hw
  have hz := vertex_score hc hr hu hv hk (by
    rw [Diameter.splice_start hc hr.1]
    exact hb c ⟨hi,le_rfl,hw.2.1⟩)
    (hb _ ⟨.inl rfl,hk.1,hk.2.1.trans hk.2.2⟩)
    (hb _ ⟨.inr (.inl rfl),hk.1.trans hk.2.1,hk.2.2⟩)
  rw [h₁,h₂] at hz
  obtain ⟨n,f,r,_,he⟩ := vertex_price_list (p.site c) (p.site e) J U V
  refine cyl_compete hf ⟨n,f,r,he⟩ hz fun q z hq => ?_
  obtain ⟨u,hu',hx,hy,hg⟩ := vertex_join hc hu hv hq
  obtain ⟨m,hm,hx',hy',hm'⟩ := splice_replace hc hs hw hu' hx hy
  have h := own_bound hp hm hx' hy'
  rw [hm',hg] at h
  linarith only [h]

end ThroughContender

end TetrominoDeposition.Shells.Interior.BarIn
