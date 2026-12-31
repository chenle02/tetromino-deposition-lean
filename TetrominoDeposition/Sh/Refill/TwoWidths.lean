/- Le Chen. R4. Nested tests. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Refill.Thin
public import TetrominoDeposition.Sh.Refill.FailurePair
public import TetrominoDeposition.Sh.Refill.RegularOrigin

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

variable {S : Scales} {g : ℝ → ℝ} {d : Data} {o : Cut} {m : Counts}
  {r D₀ ξ γ w ρ ζ b b₀ : ℝ}

lemma Tests.combine (h : Tests S d m o r D₀ ξ ξ 1) (h' : Tests S d m o r D₀ γ γ w)
    (hb : 0 < S.B r) : Tests S d m o r D₀ ξ (min ξ γ) w := by
  intro J
  refine ⟨(h J).1,fun p q hp hq => ?_⟩
  have he := mul_le_mul_of_nonneg_right (min_le_right ξ γ) hb.le
  exact (h' J).2 p q ⟨Box.more hp.1 he,hp.2⟩ ⟨Box.more hq.1 he,hq.2⟩

def OneWidth (S : Scales) (ρ ζ b₀ : ℝ) : Prop :=
  ∀ D₀ e w : ℝ, 1 ≤ D₀ → e ∈ Ioo 0 1 → 0 < w →
    ∃ γ A c n₀ : ℝ, 0 < γ ∧ 0 < A ∧ 0 < c ∧ 1 ≤ n₀ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ d : Data, n₀ ≤ d.n → Regime S ρ ζ d →
      ∃ E : Set Ω, MeasurableSet E ∧ P.real Eᶜ ≤ A*d.n^(-c) ∧
        ∀ ω ∈ E, ∀ o ∈ bulk d.n d.T ρ, (trial d (N ω) o).Quiet →
          ∀ p, Witness d (N ω) o (cap b₀ d.n) p →
            Most ρ d.n e fun j => Tests S d (N ω) o (radius j) D₀ γ γ w

lemma two_widths (hs : S.Physical g) (hl : AnchorVacancyLaws.{u})
    (hm : MassBound.{u} S 4 (1/4) b) (hp : Positive.{u} S ρ ζ b₀)
    (h : OneWidth.{u} S ρ ζ b₀) : Meetings.{u} S ρ ζ b₀ := by
  intro D₀ e hD he
  have he' : e/2 ∈ Ioo (0:ℝ) 1 := ⟨half_pos he.1,by linarith [he.2]⟩
  obtain ⟨ξ,A,c,t,hξ,hA,hc,_,h₁⟩ := h D₀ (e/2) 1 hD he' one_pos
  refine ⟨ξ,hξ,fun w hw => ?_⟩
  obtain ⟨γ,B,a,l,hγ,hB,ha,_,h₂⟩ := h D₀ (e/2) w hD he' hw
  obtain ⟨K,κ,k,hK,hκ,hk,h₃⟩ := thin hs hl hm hp (add_pos hA hB) (lt_min hc ha)
  refine ⟨min ξ γ,K,κ,max k (max t l),lt_min hξ hγ,min_le_left _ _,hK,hκ,
    hk.trans (le_max_left _ _),?_⟩
  intro Ω _ P _ N hN d hn hd
  obtain ⟨hh,ht,hl'⟩ := (show k ≤ d.n ∧ t ≤ d.n ∧ l ≤ d.n by simpa only [max_le_iff] using hn)
  obtain ⟨E,hE,hE',h₄⟩ := h₁ Ω P N hN d ht hd
  obtain ⟨F,hF,hF',h₅⟩ := h₂ Ω P N hN d hl' hd
  have hcost : P.real (E ∩ F)ᶜ ≤ (A+B)*d.n^(-min c a) := by
    rw [compl_inter,add_mul]
    exact (measureReal_union_le _ _).trans (add_le_add
      (hE'.trans (relax hd.1.1 hA.le le_rfl (min_le_left _ _)))
      (hF'.trans (relax hd.1.1 hB.le le_rfl (min_le_right _ _))))
  obtain ⟨G,hG,hsub⟩ := h₃ Ω P N hN d hh hd _ (hE.inter hF) hcost
  refine ⟨G,hG,fun ω hω o ho hcon => ?_⟩
  obtain ⟨p,q,hw'⟩ := ((hG.2.2.2 ω hω).2 o ho hcon).1.2
  let f : Bool → History := fun J => if J then p else q
  have hf : Witness d (N ω) o (cap b₀ d.n) f := hw'
  exact split_most (h₄ ω (hsub hω).1 o ho hcon.2.1 f hf)
    (h₅ ω (hsub hω).2 o ho hcon.2.1 f hf) (by linarith)
    (fun j _ u v => u.combine v (hs.pos _ (Variables.radius_pos j)))

end TetrominoDeposition.Sh.Refill
