/-
Le Chen. T:sh-order, I10f. Following a prescribed number of decisions on a larger clock.
Book, Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightLocalProofFirst

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.LocalBox

open Graphical Shells
open Anchor (Span axis pre post)

open CuttingPlanarity

variable {n m : Counts} {a b : Layer} {p : History} {I J K : Set ℤ} {v : ℝ}

/-- Follow at most L original launches. At extra rings take the paid
stay. After reaching the budget, remain at the last site. -/
lemma follow (h : adds n m) (hab : Span a b) (hp : path n a b p)
    (hc : p.Confined none J) (L : ℕ)
    (hK : ∀ j ∈ J, |j-p.start| ≤ (L:ℤ) → j ∈ K) :
    ∃ q, path m a b q ∧ q.start = p.start ∧ q.Confined none K ∧
      (p.steps.length ≤ L → q.finish = p.finish ∧ pay p ≤ pay q) ∧
      (L < p.steps.length → (3/4:ℝ)*L ≤ pay q) := by
  induction L generalizing p a with
  | zero =>
    obtain ⟨q,hq,hs,hf,hstay,hq0⟩ := still h.2.1 hab p.start
    have hi := hK _ (start_mem hp hc) (by simp)
    refine ⟨q,hq,hs,fun c _ => (hstay c).symm ▸ hi,?_,fun _ => by simpa using hq0⟩
    intro hl
    have hl' : p.steps = [] := List.length_eq_zero_iff.mp (by omega)
    refine ⟨?_,?_⟩
    · simp [hf,finish_delta hp.1,CuttingPlanarity.delta,hl']
    · simpa [pay,Bar.historyReward,hl'] using hq0
  | succ L ih =>
    have hi := hK _ (start_mem hp hc) (by rw [sub_self,abs_zero]; positivity)
    cases hl : p.steps with
    | nil =>
      obtain ⟨q,hq,hs,hf,hstay,hq0⟩ := still h.2.1 hab p.start
      refine ⟨q,hq,hs,fun c _ => (hstay c).symm ▸ hi,fun _ => ⟨?_,?_⟩,by simp⟩
      · simp [hf,finish_delta hp.1,CuttingPlanarity.delta,hl]
      · simpa [pay,Bar.historyReward,hl] using hq0
    | cons d l =>
      obtain ⟨t,hat,hr,hm,htb,r,hrp,hrc,hs,hf,hsr,hpay⟩ := first h.1 hab hp hc hl
      have hK' : ∀ j ∈ J, |j-r.start| ≤ (L:ℤ) → j ∈ K := by
        intro j hj hd
        apply hK j hj
        rw [abs_le] at hm hd ⊢
        omega
      have hj := hK' _ (start_mem hrp hrc) (by simp)
      obtain ⟨f,hf₁,hfs,hfe,hfc,hfp⟩ :=
        lead h.2.1 hab.1 hat (h.2.2 _ _ hr) hm hi (hs ▸ hj)
      obtain ⟨q,hq,hqs,hqc,hq₁,hq₂⟩ := ih htb hrp hrc hK'
      have he := hfe.trans (hs.symm.trans hqs.symm)
      obtain ⟨hw,hwf,_⟩ := Anchor.glue hf₁ hq he
      refine ⟨_,hw,hfs,Interior.cyl_join (cutting _) hf₁ hq he hfc hqc,?_,?_⟩
      · intro hle
        rw [List.length_cons] at hle
        obtain ⟨h₁,h₂⟩ := hq₁ (by rw [hsr]; omega)
        rw [pay_join,hpay]
        exact ⟨hwf.trans (h₁.trans hf),add_le_add hfp h₂⟩
      · intro hlt
        rw [List.length_cons] at hlt
        have hp' := hq₂ (by rw [hsr]; omega)
        rw [pay_join,Nat.cast_succ]
        linarith [(earns_bounds d.move).1]

lemma cost_eq (hp : path n a b p) (v : ℝ) :
    cost v p = v * (time b - time a) - pay p := by
  rw [cost,History.duration,hp.2.1,hp.2.2]

lemma persist (h : adds n m) (hab : Span a b) (hp : path n a b p)
    (hc : p.Confined none J) (v : ℝ) :
    ∃ q, path m a b q ∧ q.start = p.start ∧ q.finish = p.finish ∧
      q.Confined none J ∧ cost v q ≤ cost v p := by
  obtain ⟨q,hq,hs,hJ,hf,_⟩ := follow h hab hp hc p.steps.length (fun _ hj _ => hj)
  obtain ⟨he,hw⟩ := hf le_rfl
  refine ⟨q,hq,hs,he,hJ,?_⟩
  rw [cost_eq hp,cost_eq hq]
  exact sub_le_sub_left hw _

lemma monotone (h : adds n m) (hab : Span a b) (v r : ℝ) (I J : Set ℤ) :
    (boxGain v r a b I J n → boxGain v r a b I J m) ∧
    (boxLoss v r a b I J m → boxLoss v r a b I J n) := by
  constructor
  · intro H i hi j hj
    obtain ⟨p,hp,hs,hf,hc,hv⟩ := H i hi j hj
    obtain ⟨q,hq,hs',hf',hc',hv'⟩ := persist h hab hp hc v
    exact ⟨q,hq,hs'.trans hs,hf'.trans hf,hc',hv'.trans hv⟩
  · intro H p hp hs hc
    obtain ⟨q,hq,hs',_,hc',hv'⟩ := persist h hab hp hc v
    exact (H _ hq (hs'.symm ▸ hs) hc').trans_le hv'

end TetrominoDeposition.Sh.Upright.LocalBox
