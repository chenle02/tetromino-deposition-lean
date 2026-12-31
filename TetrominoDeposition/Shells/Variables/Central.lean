/-
Le Chen. The two time faces retained for a free end. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.FreeStart

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}
variable {l r e : Layer} {s t U : ℝ} {F : ℝ → ℝ}
variable {δ η σ θ K H U G : ℝ}

structure Central (p : History) (o : ZeroOption) (T : ℝ) (l r : Layer) : Prop
    extends Core p o l r where
  short : elapsed l r ≤ 2*T
  keep : ∀ d, p.On o d → nearTime T d → d ∈ Icc l r
  early : l = p.first ∨ l ≤ before 0
  late : r = p.last ∨ after 0 ≤ r

lemma central_exists (hp : p.Valid X o) (ht : 0 < T)
    (hd : p.On o d) (hdt : nearTime T d) : ∃ l r, Central p o T l r := by
  let l := max p.first (before (-T))
  let r := min p.last (after T)
  have h : ∀ c, p.On o c → nearTime T c → c ∈ Icc l r := by
    intro c hc hct
    have hg := abs_le.mp hct
    have hl : before (-T) ≤ c := by
      rcases hg.1.eq_or_lt with he|he
      · rw [he];exact before_le c
      · exact (earlier (a:=before (-T)) (b:=c) he).le
    have hr : c ≤ after T := by
      rcases hg.2.eq_or_lt with he|he
      · rw [← he];exact le_after c
      · exact (earlier (a:=c) (b:=after T) he).le
    exact ⟨max_le hc.2.1 hl,le_min hc.2.2 hr⟩
  have h₁ := h _ hd hdt
  have he : l = p.first ∨ l = before (-T) := max_choice _ _
  have hf : r = p.last ∨ r = after T := min_choice _ _
  have hl : IsLayer o l := he.elim (fun h' => h'.symm ▸ hp.1)
    (fun h' => h'.symm ▸ before_layer _ _)
  have hr : IsLayer o r := hf.elim (fun h' => h'.symm ▸ hp.2.1)
    (fun h' => h'.symm ▸ after_layer _ _)
  refine ⟨l,r,⟨⟨hl,le_max_left _ _,h₁.1.trans hd.2.2⟩,
    ⟨hr,hd.2.1.trans h₁.2,min_le_left _ _⟩,h₁.1.trans h₁.2⟩,?_,h,
    he.imp_right (fun h' => h'.le.trans (earlier (a:=before (-T)) (b:=before 0) (neg_lt_zero.mpr ht)).le),
    hf.imp_right (fun h' => (earlier (a:=after 0) (b:=after T) ht).le.trans h'.ge)⟩
  have hx : -T ≤ time l := time_mono (le_max_right p.first (before (-T)))
  have hy : time r ≤ T := time_mono (min_le_right p.last (after T))
  unfold elapsed
  linarith

lemma Central.outside (g : Central p o T l r) (h : Around p o l r a b) :
    (p.first = a ∨ a ≤ before 0) ∧ (b = p.last ∨ after 0 ≤ b) := by
  constructor
  · exact g.early.imp (fun e => le_antisymm h.left.2.1 (h.lo.trans e.le)) (h.lo.trans ·)
  · exact g.late.imp (fun e => le_antisymm h.right.2.2 (e.ge.trans h.hi)) (·.trans h.hi)

lemma Central.crosses (g : Central p o T l r) (h : Around p o l r a b)
    (hl : time p.first ≤ 0) (hr : 0 ≤ time p.last) :
    time a ≤ 0 ∧ 0 ≤ time b := by
  obtain ⟨h₁,h₂⟩ := g.outside h
  exact ⟨h₁.elim (fun e => e ▸ hl) (fun h' => time_mono h'),
    h₂.elim (fun e => e.symm ▸ hr) (fun h' => time_mono h')⟩

end TetrominoDeposition.Shells.Variables
