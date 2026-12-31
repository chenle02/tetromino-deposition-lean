/-
Le Chen. Erasing the middle option on the two exterior pieces. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Replacement

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

lemma ordinary_time (a : Layer) : time (ordinary a) = time a := by
  by_cases h : a = between
  · simp [h,ordinary]
  · rw [ordinary,ite_eq_right h]

lemma ordinary_layer (ha : IsLayer o a) : IsLayer none (ordinary a) := by
  unfold ordinary
  split
  · exact before_layer _ _
  · next h =>
    rcases ha with h'|h'|⟨_,h'⟩
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact (h h').elim

lemma preserve_exterior (hc : Cutting X) (hp : p.Valid X o)
    (ha : p.On o a) (hb : p.On o b) (hab : a ≤ b)
    (h : a = b ∨ Passive a b) (v : ℝ) :
    ∃ w, Endpoints X none (ordinary a) (ordinary b) (p.site a) (p.site b) w ∧
      w.cost v = (p.restrict a b).cost v := by
  rcases h with rfl|h
  · exact ⟨_,identity_valid X (ordinary_layer ha.1) _,by
      rw [empty_cut];simp [History.cost,History.reward,History.duration,idle]⟩
  rw [ordinary,ite_eq_right (h.sub le_rfl hab).not_between,
    ordinary,ite_eq_right (h.sub hab le_rfl).not_between]
  exact ⟨_,h.endpoints (cut_endpoints hc hp ha hb hab) none,rfl⟩

variable {m : ℕ} {site : Fin m → ℤ} {offer : Fin m → ℝ}

def Offered (X : AxisZ) (o : ZeroOption) (v s : ℝ) (p : History) :=
  p.Valid X o ∧ ∀ q : History, q.Across X none (ordinary p.first) (ordinary p.last) →
    q.start = p.start → p.cost v ≤ q.cost v + s

lemma Competes.offered (h : Competes X o (Free site offer) B p) (v : ℝ)
    (bound : ∀ k, nearSite R (site k)) : Offered X o v B p ∧ nearSite R p.start := by
  rcases h with ⟨w,s,hmax,⟨hp,r,⟨l,t,⟨k,hk,hk'⟩,ht,he⟩,hs⟩,hslack⟩
  refine ⟨⟨hp.1,?_⟩,hk ▸ bound k⟩
  intro q hq hstart
  have hx : Scores (fun u => u.Across X none (ordinary p.first) (ordinary p.last))
      (Free site offer) q (r+q.reward) :=
    ⟨hq,r,⟨l,t,⟨k,hk.trans hstart.symm,hk'⟩,ht,he⟩,rfl⟩
  rcases hmax with ⟨_,hfalse⟩|⟨w',hw,hww⟩
  · exact (WithBot.coe_ne_bot hfalse).elim
  have h' : r+(q.reward:ℝ) ≤ w' := hw.2 (show _ ∈ _ from ⟨q,hx⟩)
  have hd : q.duration = p.duration := by
    rw [History.duration,hq.2.2,hq.2.1,ordinary_time,ordinary_time];rfl
  rw [History.cost,History.cost,hd]
  linarith only [h',WithBot.coe_inj.mp hww,hslack,hs]

/-- All of the permitted difference between the two scores can
be charged to any one subinterval that contains the change at zero. -/
lemma Offered.piece {v s : ℝ} (h : Offered X o v s p) (hc : Cutting X)
    (ha : p.On o a) (hb : p.On o b) (hab : a ≤ b)
    (hl : p.first = a ∨ a ≤ before 0) (hr : b = p.last ∨ after 0 ≤ b) :
    Comparison X v s (p.restrict a b) := by
  have hp := h.1
  refine ⟨none,ordinary a,ordinary b,ordinary_layer ha.1,ordinary_layer hb.1,
    ordinary_time _,ordinary_time _,?_⟩
  intro q hq
  obtain ⟨l,he,hl'⟩ := preserve_exterior hc hp (on_first hp) ha ha.2.1
    (hl.imp_right Or.inl) v
  obtain ⟨r,hf,hr'⟩ := preserve_exterior hc hp hb (on_last hp) hb.2.2
    (hr.imp_right Or.inr) v
  rw [(cut_endpoints hc hp ha hb hab).2.2] at hq
  obtain ⟨w,hw,hw'⟩ := paste hc he hq hf v
  have g := h.2 w hw.1 (hw.2.1.trans (at_first hp))
  rw [hw',hl',hr',cost_three hc hp ha hb hab] at g
  linarith

end TetrominoDeposition.Shells.Variables
