/-
Le Chen. D. The observation is at the low end of the tested window. Cut a near-optimal
history at the slab top, then optimize its entire remaining continuation there.
-/
module

public import TetrominoDeposition.Sh.Spatial.CountLocal
public import TetrominoDeposition.Sh.Contacts.ReadyEarn

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.AnchorMoment

open Graphical Shells
open Anchor (path pay pre post)
open AnchorTest (free band)
open Contacts (Change)

variable {n m : Counts} {t r s u v y ℓ : Time} {w h : ℝ} {i z k : ℤ}
  {p : History} {K : ℕ}

open Contacts (RegularWindow continuation pay_le_continuation)
variable {S R : Time}

lemma window_travel (H : RegularWindow n S R i (400*R) h)
    (hn : good n) (hR : h ≤ (R:ℝ)) (hlo : S-R ≤ s) (hsy : s ≤ y) (hy : y ≤ S)
    (hp : path n (pre y) (pre s) p)
    (hc : |(p.finish:ℝ)-i| ≤ 400*R ∨ |(p.start:ℝ)-i| ≤ 400*R) :
    |(p.finish:ℝ)-p.start| ≤ 300*R := by
  obtain ⟨⟨k,hr⟩,_⟩ := (Anchor.moves_iff (x := p.finish) (i := p.start)
    (cs := p.word) (v := pay p) hn hsy).mpr ⟨p,hp,rfl,rfl,rfl,rfl⟩
  have he : |(p.finish:ℝ)-p.start| ≤ (p.word.length:ℝ) := by
    exact_mod_cast (Cell.cell_size hr).1
  refine he.trans (((H.2 s y hlo hsy hy).2 _ _ k _ hc hr).trans ?_)
  have ht : (y:ℝ) ≤ s + R := by exact_mod_cast hy.trans (tsub_le_iff_right.mp hlo)
  linarith only [ht,hR,NNReal.coe_nonneg R]

lemma window_confined (H : RegularWindow n S R i (400*R) h)
    (hn : good n) (hR : h ≤ (R:ℝ)) (hlo : S-R ≤ s) (hsu : s ≤ u) (hv : v ≤ S)
    (hw : w+1 ≤ h) (he : |(z:ℝ)-i| ≤ 300*R) : confinedAt n s u v z i w (700*R) := by
  intro y hy q hq hb
  have hc := RegularWindow.nearby he ((show |(q.start:ℝ)-z| ≤ w+1 from hb).trans (hw.trans hR))
  have hd := window_travel H hn hR hlo (hsu.trans hy.1.le) (hy.2.trans hv) hq (.inr hc)
  exact (abs_sub_le _ _ _).trans (by linarith only [hc,hd])

/-- A counted site identifies a slab centre near it. The old suffix
need not be optimal and need not satisfy a segment test. -/
lemma counted_prefix (H : RegularWindow n S R i (400*R) h)
    (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n) (hR : h ≤ (R:ℝ))
    (hlo : S-R ≤ t-r) (hsy : t-r ≤ y) (hy : y ≤ S) (ht : S ≤ t)
    (hi : i ∈ sites n t r h) :
    ∃ z : ℤ, |(z:ℝ)-i| ≤ 300*R ∧ ∃ q, path n (pre t) (pre y) q ∧
      q.start = 0 ∧ q.finish = z ∧ continuation n t 0 - h ≤ pay q + continuation n y z := by
  obtain ⟨p,hp',h0,hi',hpay⟩ := (sites_iff_history hn).mp hi
  have I : pre y ∈ Icc (pre t) (pre 0) :=
    ⟨(Anchor.span_pre (hy.trans ht)).2.2.1,(Anchor.span_pre (show 0 ≤ y from bot_le)).2.2.1⟩
  have J : pre (t-r) ∈ Icc (pre y) (pre 0) :=
    ⟨(Anchor.span_pre hsy).2.2.1,(Anchor.span_pre (show 0 ≤ t-r from bot_le)).2.2.1⟩
  obtain ⟨hq,hr,hf,ha,_⟩ := Anchor.cut_path hp' (.inl rfl) I
  obtain ⟨hb,_,hb',hb'',_⟩ := Anchor.cut_path hr (.inl rfl) J
  refine ⟨p.site (pre y),?_,_,hq,ha.trans h0,hf,?_⟩
  · have he : (p.restrict (pre y) (pre 0)).site (pre (t-r)) = i :=
      (CuttingPlanarity.site_piece hp'.1.2.2.2.1 J).trans hi'
    have hd := window_travel H hn hR hlo hsy hy hb (.inl (by
      rw [hb',he,sub_self,abs_zero]
      positivity))
    rw [hb',he,hb'',abs_sub_comm] at hd
    exact hd
  · rw [Anchor.pay_split hp' (Anchor.on_path hp' (.inl rfl) I)] at hpay
    exact hpay.trans (add_le_add le_rfl (pay_le_continuation hp hs hn hr))

end TetrominoDeposition.Sh.AnchorMoment
