/- Le Chen. R1. Positive cuts. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.PositiveCuts.Remove

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Refill
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

variable {d : Data} {n : Counts} {o : Cut} {C R H L D : ℝ}

def Close (d : Data) (n : Counts) (H D : ℝ) : Prop :=
  ∀ A ∈ ({d.A,d.right} : Set Sources), ∀ p q, d.nearWinner n A H p → d.nearWinner n A H q →
    ∀ c, Span (pre d.T) c → Span c (post 0) → |(p.site c : ℝ) - q.site c| ≤ D

lemma widen {A : Sources} {x : ℤ} {p : History} {c : Layer}
    (h : Vacancy.Through n d.T A c x R p) (hle : R ≤ L) :
    Vacancy.Through n d.T A c x L p ∧ d.nearWinner n A L p := by
  obtain ⟨hp,he,i,hi,ha,hc,hl,hu⟩ := h
  exact ⟨⟨hp,he,i,hi,ha,hc,hl,hu.trans hle⟩,
    hp,_,⟨i,hi,rfl⟩,hl,hu.trans hle⟩

lemma reference (hw : Vacancy.Witnesses n d.T d.A d.right o R) (hl : R ≤ H) (J : Bool) :
    ∃ p, d.nearWinner n ((trial d n o).cls J) H p ∧
      |(p.site (Vacancy.face d.T o.1.toNNReal) : ℝ) - o.2| ≤ 1 := by
  obtain ⟨_,p,q,hp,hq,_⟩ := hw
  cases J
  · refine ⟨q,(widen hq hl).2,?_⟩
    rw [hq.2.1]; simp
  · refine ⟨p,(widen hp hl).2,?_⟩
    rw [hp.2.1]; simp

lemma small_of_close {S : Scales} {ρ ε : ℝ} (hn : good n)
    (hc : d.Control n C R) (hw : Vacancy.Witnesses n d.T d.A d.right o (5*R+5))
    (hr : 0 ≤ R) (hl : 5*R+5 ≤ L) (hh : 6*L ≤ H) (hd : Close d n H D)
    (hs : ∀ j ∈ scales ρ d.n, L ≤ ε * S.B (radius j) ∧ D+3 ≤ ε * S.W (radius j)) :
    Small S ρ L ε d n o := by
  refine ⟨?_,?_⟩
  · obtain ⟨hb,p,q,hp,hq,ha⟩ := hw
    exact ⟨hb,p,q,(widen hp hl).1,(widen hq hl).1,ha⟩
  intro j hj
  obtain ⟨hB,hW⟩ := hs j hj
  refine ⟨hB,?_⟩
  intro opt _ J p i q v hv
  obtain ⟨hi,hq,w,r,hw',he,hoff,hv',hr'⟩ := remove hn hc hv
  change v ≤ Vacancy.maximum n d.T ((trial d n o).cls J) + ε * S.B (radius j) ∧
    (Vacancy.maximum n d.T ((trial d n o).cls J) - 5*L ≤ v → _)
  refine ⟨by linarith,fun hnear => ?_⟩
  obtain ⟨u,hu,hx⟩ := reference hw (show 5*R+5 ≤ H by linarith) J
  obtain ⟨h₁,h₂⟩ := spans d.T o.1.toNNReal
  have hdist := hd _ (cls_mem J) w u ⟨hw',r,hoff,by constructor <;> linarith⟩ hu _ h₁ h₂
  rw [he] at hdist
  have hi' : |(i : ℝ)-p.finish| ≤ 1 := by exact_mod_cast hi
  have hq' : |(q.start : ℝ)-p.finish| ≤ 2 := by exact_mod_cast hq
  simp only [AtCut, abs_le] at *
  constructor
  · constructor <;> linarith
  · constructor <;> constructor <;> linarith

end TetrominoDeposition.Sh.Refill
