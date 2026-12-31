/-
Le Chen. T:sh-order, I10d. P:sh-bar-count III.2. Book, Chapter 20. Reconnect the same
pair of sites after replacing a block. Adapted from Shells.Tilted.Cut and
Shells.Diameter.SpliceJoin, SplicePanels.
-/
module

public import TetrominoDeposition.Sh.UprightTiltedProofRead
public import TetrominoDeposition.Shells.Tilted.Cut

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.TiltedPanel

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)
open Shells.Tilted

open Diameter

variable {X Y : AxisZ} {q : History} {a r : ℝ} {m : ℕ}

lemma paid_shift (X Y : AxisZ) (a b t : ℝ) (_ht : 0 ≤ t)
    (h : ∀ s ∈ Ico 0 t, ∀ z, Launch X (a+s) z ↔ Launch Y (b+s) z)
    (p : History) (hp : Diameter.panel a t X p) :
    ∃ q, Diameter.panel b t Y q ∧ q.start = p.start ∧ q.finish = p.finish ∧
      q.word = p.word ∧ pay q = pay p ∧ q.duration = p.duration := by
  refine ⟨_,move_panel h hp,rfl,Slab.carry_finish _ _,PanelShift.carry_word _ _,?_,
    PanelShift.carry_duration _ _⟩
  simpa only [cost,zero_mul,zero_sub,neg_inj] using Slab.carry_cost (b-a) 0 p

section

variable {p q r : History} {u a b v : Layer}

lemma paid_join (h : Cutting X)
    (hp : p.Across X none u a) (hq : q.Across X none a b) (hr : r.Across X none b v)
    (hpq : p.finish = q.start) (hqr : q.finish = r.start) :
    ∃ w : History, w.Across X none u v ∧ w.start = p.start ∧ w.finish = r.finish ∧
      Upright.pay w = Upright.pay p + Upright.pay q + Upright.pay r := by
  obtain ⟨he,hf⟩ := splice_two h hp hq hpq
  obtain ⟨hw,hg⟩ := splice_two h he hr (hf.trans hqr)
  exact ⟨_,hw,rfl,hg,by rw [join_pay,join_pay]⟩

end

section

variable {p : History} {t : ℝ}

lemma paid_panels (h : Cutting X) (hp : p.Valid X none) (ht : 0 ≤ t)
    (hw : p.Within (before a) (before (a+m*t))) (v : ℝ) :
    (∀ j < m, Diameter.panel (a+j*t) t X (splicePanel p a t j)) ∧
    (∀ j, j+1 < m → (splicePanel p a t j).finish = (splicePanel p a t (j+1)).start) ∧
    (∑ j ∈ Finset.range m, Upright.cost v (splicePanel p a t j)) =
      Upright.cost v (p.restrict (before a) (before (a+m*t))) := by
  refine ⟨fun j hj => ?_,fun j hj => ?_,?_⟩
  · have he := (splice_restrict h hp (.inl rfl) (.inl rfl) (splicePanel_within ht hw hj)).1
    have he' : spliceFace a t (j+1) = before (a+j*t+t) := by
      unfold spliceFace
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc]
    unfold Diameter.panel
    rw [← he']
    exact he
  · exact splicePanel_end h hp ht hw (Nat.lt_of_succ_lt hj)
  · have hf : p.Within (spliceFace a t 0) (spliceFace a t m) := by
      rw [spliceFace_zero]
      exact hw
    have he := part_cost_sum h hp (spliceFace_mono a ht) (fun j => .inl rfl) hf v
    rw [spliceFace_zero] at he
    exact he

end

/-- P_k, the cost of the path in the interval k. -/
def pieceCost (q : History) (a r w : ℝ) (k : ℕ) : ℝ := Upright.cost w (splicePanel q a r k)

lemma block_pieces (h : Cutting X) (hr : 0 < r) (hq : Diameter.panel a (m*r) X q) {i n : ℕ}
    (hin : i+n ≤ m) (w : ℝ) :
    Diameter.panel (a+i*r) (n*r) X (cutOut q a r i n) ∧
      (cutOut q a r i n).start = q.site (before (a+i*r)) ∧
      (cutOut q a r i n).finish = q.site (before (a+i*r+n*r)) ∧
      Upright.cost w (cutOut q a r i n) = block (pieceCost q a r w) i n ∧
      ((cutOut q a r i n).displacement:ℝ) = block (pieceMove q a r) i n := by
  have hw := within_block hr hq hin
  obtain ⟨h₁,h₂,h₃⟩ := splice_restrict h hq.1 (.inl rfl) (.inl rfl) hw
  obtain ⟨-,-,h₄⟩ := paid_panels h hq.1 hr.le hw w
  have e : ∀ j, splicePanel q (a+i*r) r j = splicePanel q a r (i+j) := fun j => by
    unfold splicePanel spliceFace
    rw [face_shift,face_shift,add_assoc]
  refine ⟨h₁,h₂,h₃,?_,?_⟩
  · simp only [e] at h₄
    exact h₄.symm
  · have h₅ : ∀ j ∈ Finset.range n, pieceMove q a r (i+j) =
        (q.site (before (a+i*r+((j+1:ℕ):ℝ)*r)):ℝ)-q.site (before (a+i*r+(j:ℝ)*r)) := by
      intro j hj
      rw [pieceMove,← e,History.displacement,Int.cast_sub,
        splicePanel_end h hq.1 hr.le hw (Finset.mem_range.mp hj),splicePanel_start]
    rw [block,Finset.sum_congr rfl h₅,
      Finset.sum_range_sub (fun j : ℕ => (q.site (before (a+i*r+(j:ℝ)*r)):ℝ)),
      History.displacement]
    have h₂ : (cutOut q a r i n).start = _ := h₂
    have h₃ : (cutOut q a r i n).finish = _ := h₃
    rw [h₃,h₂,Int.cast_sub,Nat.cast_zero,zero_mul,add_zero]

/-- Costs of two paths over the same duration differ by their rewards. -/
lemma cost_panel {p : History} {t w : ℝ} (hp : Diameter.panel a t X p) : Upright.cost w p = t*w-Upright.pay p := by
  rw [Upright.cost,panel_duration hp]
  ring

/-- Replace a block by a path of a second sample which agrees outside the block. -/
lemma replace_block (hX : Cutting X) (hY : Cutting Y) (hr : 0 < r) (hq : Diameter.panel a (m*r) X q)
    {i n : ℕ} (hin : i+n ≤ m)
    (hXY : ∀ t, a ≤ t → t < a+m*r → ¬(a+i*r ≤ t ∧ t < a+i*r+n*r) →
      ∀ z, Launch X t z ↔ Launch Y t z)
    {p : History} (hp : Diameter.panel (a+i*r) (n*r) Y p) (hs : p.start = (cutOut q a r i n).start)
    (hf : p.finish = (cutOut q a r i n).finish) (w : ℝ) :
    ∃ q' : History, Diameter.panel a (m*r) Y q' ∧ q'.start = q.start ∧ q'.finish = q.finish ∧
      Upright.cost w q' = Upright.cost w q-Upright.cost w (cutOut q a r i n)+Upright.cost w p := by
  have hw := within_block hr hq hin
  obtain ⟨hc,e₁,e₂,-,-⟩ := block_pieces hX hr hq hin w
  obtain ⟨hl,l₁,l₂,hu,u₁,u₂⟩ := splice_outer hX hq (.inl rfl) (.inl rfl) hw
  have hi₀ : (0:ℝ) ≤ i*r := by positivity
  have hn₀ : (0:ℝ) ≤ n*r := by positivity
  have hm : (i:ℝ)*r+n*r ≤ m*r := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hin) hr.le
  obtain ⟨l,hl',a₁,a₂,-,a₃,-⟩ := paid_shift X Y a a (i*r) hi₀
    (fun s hs z => hXY (a+s) (by linarith [hs.1]) (by linarith [hs.2])
      (fun k => by linarith [hs.2,k.1]) z) _ hl
  let b := a+i*r+n*r
  have eb : b+(a+m*r-b) = a+m*r := by ring
  have hu₀ : Diameter.panel b (a+m*r-b) X (q.restrict (before b) q.last) := by
    change (q.restrict (before b) q.last).Across X none (before b) (before (b+(a+m*r-b)))
    rw [eb]
    exact hu
  obtain ⟨u,hu',b₁,b₂,-,b₃,-⟩ := paid_shift X Y b b (a+m*r-b) (by simp only [b]; linarith)
    (fun s hs z => hXY (b+s) (by simp only [b]; linarith [hs.1]) (by linarith [hs.2])
      (fun k => by
        have h₁ := hs.1
        have h₂ : b+s < b := k.2
        linarith) z) _ hu₀
  have hu'' : u.Across Y none (before b) (before (a+m*r)) := by
    have := hu'
    change u.Across Y none (before b) (before (b+(a+m*r-b))) at this
    rwa [eb] at this
  obtain ⟨q',hq',c₁,c₂,c₃⟩ := paid_join hY hl' hp hu''
    (a₂.trans (l₂.trans (e₁.symm.trans hs.symm)))
    (hf.trans (e₂.trans (u₁.symm.trans b₁.symm)))
  refine ⟨q',hq',c₁.trans (a₁.trans l₁),c₂.trans (b₂.trans u₂),?_⟩
  have hR := three_pay hX hq.1 (.inl rfl) (.inl rfl) hw
  have hR' : (Upright.pay q':ℝ) = Upright.pay q-Upright.pay (cutOut q a r i n)+Upright.pay p := by
    have : Upright.pay q' = Upright.pay q-Upright.pay (cutOut q a r i n)+Upright.pay p := by
      rw [c₃,a₃,b₃,hR]
      change _ = _+Upright.pay (cutOut q a r i n)+_-_+_
      ring
    exact this
  rw [cost_panel hq',cost_panel hq,cost_panel hc,cost_panel hp,hR']
  ring

/-- Each block of a path of least cost between its ends has least cost between its ends. -/
lemma block_least (h : Cutting X) (hr : 0 < r) (hq : Diameter.panel a (m*r) X q) {w : ℝ}
    (hmin : ∀ q', Diameter.panel a (m*r) X q' → q'.start = q.start → q'.finish = q.finish →
      Upright.cost w q ≤ Upright.cost w q') {i n : ℕ} (hin : i+n ≤ m) {p : History}
    (hp : Diameter.panel (a+i*r) (n*r) X p) (hs : p.start = (cutOut q a r i n).start)
    (hf : p.finish = (cutOut q a r i n).finish) : Upright.cost w (cutOut q a r i n) ≤ Upright.cost w p := by
  obtain ⟨q',h₁,h₂,h₃,h₄⟩ := replace_block h h hr hq hin (fun _ _ _ _ _ => Iff.rfl) hp hs hf w
  have := hmin q' h₁ h₂ h₃
  linarith

end TetrominoDeposition.Sh.Upright.TiltedPanel
