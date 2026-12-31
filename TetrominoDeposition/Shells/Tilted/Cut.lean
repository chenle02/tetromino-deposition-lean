/-
Le Chen. Blocks of consecutive intervals of a path, and the path which replaces one block
in a second sample. Deterministic. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Tilted.Pieces
public import TetrominoDeposition.Shells.Tilted.Compact
public import TetrominoDeposition.Shells.PanelShift.Closure
public import TetrominoDeposition.Shells.Diameter.SpliceJoin

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Tilted

open Cell (AxisZ)
open Diameter

variable {X Y : AxisZ} {q : History} {a r : ℝ} {m : ℕ}

/-- P_k, the cost of the path in the interval k. -/
def pieceCost (q : History) (a r w : ℝ) (k : ℕ) : ℝ := (splicePanel q a r k).cost w

/-- The displacement of the path in the interval k. -/
def pieceMove (q : History) (a r : ℝ) (k : ℕ) : ℝ := ((splicePanel q a r k).displacement:ℝ)

/-- The path in the intervals i, ..., i+n-1. -/
def cutOut (q : History) (a r : ℝ) (i n : ℕ) : History :=
  q.restrict (before (a+i*r)) (before (a+i*r+n*r))

lemma face_shift (i j : ℕ) : before (a+i*r+j*r) = before (a+((i+j:ℕ):ℝ)*r) := by
  congr 1
  push_cast
  ring

lemma within_block (hr : 0 < r) (hq : panel a (m*r) X q) {i n : ℕ} (hin : i+n ≤ m) :
    q.Within (before (a+i*r)) (before (a+i*r+n*r)) := by
  have hm := spliceFace_mono a hr.le
  have h₁ : before a ≤ before (a+i*r) := by
    rw [← spliceFace_zero a r]; exact hm (Nat.zero_le i)
  have h₂ : before (a+i*r) ≤ before (a+i*r+n*r) := by
    rw [face_shift]; exact hm (Nat.le_add_right i n)
  have h₃ : before (a+i*r+n*r) ≤ before (a+m*r) := by
    rw [face_shift]; exact hm hin
  exact ⟨hq.2.1.trans_le h₁,h₂,h₃.trans_eq hq.2.2.symm⟩

lemma block_pieces (h : Cutting X) (hr : 0 < r) (hq : panel a (m*r) X q) {i n : ℕ}
    (hin : i+n ≤ m) (w : ℝ) :
    panel (a+i*r) (n*r) X (cutOut q a r i n) ∧
      (cutOut q a r i n).start = q.site (before (a+i*r)) ∧
      (cutOut q a r i n).finish = q.site (before (a+i*r+n*r)) ∧
      (cutOut q a r i n).cost w = block (pieceCost q a r w) i n ∧
      ((cutOut q a r i n).displacement:ℝ) = block (pieceMove q a r) i n := by
  have hw := within_block hr hq hin
  obtain ⟨h₁,h₂,h₃⟩ := splice_restrict h hq.1 (.inl rfl) (.inl rfl) hw
  obtain ⟨-,-,h₄⟩ := splice_panels h hq.1 hr.le hw w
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
lemma cost_panel {p : History} {t w : ℝ} (hp : panel a t X p) : p.cost w = t*w-p.reward := by
  rw [History.cost,panel_duration hp]
  ring

/-- Replace a block by a path of a second sample which agrees outside the block. -/
lemma replace_block (hX : Cutting X) (hY : Cutting Y) (hr : 0 < r) (hq : panel a (m*r) X q)
    {i n : ℕ} (hin : i+n ≤ m)
    (hXY : ∀ t, a ≤ t → t < a+m*r → ¬(a+i*r ≤ t ∧ t < a+i*r+n*r) →
      ∀ z, Launch X t z ↔ Launch Y t z)
    {p : History} (hp : panel (a+i*r) (n*r) Y p) (hs : p.start = (cutOut q a r i n).start)
    (hf : p.finish = (cutOut q a r i n).finish) (w : ℝ) :
    ∃ q' : History, panel a (m*r) Y q' ∧ q'.start = q.start ∧ q'.finish = q.finish ∧
      q'.cost w = q.cost w-(cutOut q a r i n).cost w+p.cost w := by
  have hw := within_block hr hq hin
  obtain ⟨hc,e₁,e₂,-,-⟩ := block_pieces hX hr hq hin w
  obtain ⟨hl,l₁,l₂,hu,u₁,u₂⟩ := splice_outer hX hq (.inl rfl) (.inl rfl) hw
  have hi₀ : (0:ℝ) ≤ i*r := by positivity
  have hn₀ : (0:ℝ) ≤ n*r := by positivity
  have hm : (i:ℝ)*r+n*r ≤ m*r := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hin) hr.le
  obtain ⟨l,hl',a₁,a₂,-,a₃,-⟩ := panelShift X Y a a (i*r) hi₀
    (fun s hs z => hXY (a+s) (by linarith [hs.1]) (by linarith [hs.2])
      (fun k => by linarith [hs.2,k.1]) z) _ hl
  let b := a+i*r+n*r
  have eb : b+(a+m*r-b) = a+m*r := by ring
  have hu₀ : panel b (a+m*r-b) X (q.restrict (before b) q.last) := by
    change (q.restrict (before b) q.last).Across X none (before b) (before (b+(a+m*r-b)))
    rw [eb]
    exact hu
  obtain ⟨u,hu',b₁,b₂,-,b₃,-⟩ := panelShift X Y b b (a+m*r-b) (by simp only [b]; linarith)
    (fun s hs z => hXY (b+s) (by simp only [b]; linarith [hs.1]) (by linarith [hs.2])
      (fun k => by
        have h₁ := hs.1
        have h₂ : b+s < b := k.2
        linarith) z) _ hu₀
  have hu'' : u.Across Y none (before b) (before (a+m*r)) := by
    have := hu'
    change u.Across Y none (before b) (before (b+(a+m*r-b))) at this
    rwa [eb] at this
  obtain ⟨q',hq',c₁,c₂,c₃⟩ := splice_join hY hl' hp hu''
    (a₂.trans (l₂.trans (e₁.symm.trans hs.symm)))
    (hf.trans (e₂.trans (u₁.symm.trans b₁.symm)))
  refine ⟨q',hq',c₁.trans (a₁.trans l₁),c₂.trans (b₂.trans u₂),?_⟩
  have hR := splice_reward hX hq.1 (.inl rfl) (.inl rfl) hw
  have hR' : (q'.reward:ℝ) = q.reward-(cutOut q a r i n).reward+p.reward := by
    have : q'.reward = q.reward-(cutOut q a r i n).reward+p.reward := by
      rw [c₃,a₃,b₃,hR]
      change _ = _+(cutOut q a r i n).reward+_-_+_
      ring
    exact_mod_cast this
  rw [cost_panel hq',cost_panel hq,cost_panel hc,cost_panel hp,hR']
  ring

/-- Each block of a path of least cost between its ends has least cost between its ends. -/
lemma block_least (h : Cutting X) (hr : 0 < r) (hq : panel a (m*r) X q) {w : ℝ}
    (hmin : ∀ q', panel a (m*r) X q' → q'.start = q.start → q'.finish = q.finish →
      q.cost w ≤ q'.cost w) {i n : ℕ} (hin : i+n ≤ m) {p : History}
    (hp : panel (a+i*r) (n*r) X p) (hs : p.start = (cutOut q a r i n).start)
    (hf : p.finish = (cutOut q a r i n).finish) : (cutOut q a r i n).cost w ≤ p.cost w := by
  obtain ⟨q',h₁,h₂,h₃,h₄⟩ := replace_block h h hr hq hin (fun _ _ _ _ _ => Iff.rfl) hp hs hf w
  have := hmin q' h₁ h₂ h₃
  linarith

end TetrominoDeposition.Shells.Tilted
