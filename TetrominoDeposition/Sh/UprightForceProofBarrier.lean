/-
Le Chen. T:sh-order, I10f. Moving the repeated-barrier estimate to a deterministic
two-sided panel. Book, Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightForceTarget
public import TetrominoDeposition.Sh.UprightRepeatProofSampling
public import TetrominoDeposition.Sh.UprightTiltedProofTest

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Forcing

open Graphical (Counts Time Clocks regular good)
open Shells Shells.Variables
open Cell (AxisZ)

open PanelShift
universe u

def AxisRepeated {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → AxisZ)
    (S : Scales) (v : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 1 ≤ C ∧
    ∀ η D D' ε : ℝ, 0 < η → 0 < D → D ≤ D' → 0 < ε → ∃ s₁ : ℝ, S.t₀ ≤ s₁ ∧
      ∀ s : ℝ, s₁ ≤ s → ∀ (a z : ℝ) (A B J : Set ℤ), A.Nonempty → B.Nonempty →
        A ⊆ siteWindow z (D*S.W s) → B ⊆ siteWindow z (D*S.W s) →
        J.OrdConnected → A ⊆ J → B ⊆ J → J ⊆ siteWindow z (D'*S.W s) →
        P.real {ω | ¬ Repetition.Joined v a s (C*(η*S.B s)) A B (f ω)} ≤
          P.real {ω | ¬ Repetition.JoinedIn v a s (η*S.B s) A B J (f ω)} ^ k + ε

lemma carry_on {r : ℝ} {p : History} {c : Layer} (hc : (carry r p).On none c) :
    p.On none (slide (-r) c) := by
  refine ⟨HistoryJoin.slide_layer hc.1,?_,?_⟩
  · apply (slide_le (r := r)).mp
    rw [slide_undo]; exact hc.2.1
  · apply (slide_le (r := r)).mp
    rw [slide_undo]; exact hc.2.2

lemma carry_restrict (r : ℝ) (p : History) (a b : Layer) :
    (carry r p).restrict (slide r a) (slide r b) = carry r (p.restrict a b) := by
  have h : (p.steps.map (PanelShift.entry r)).filter
      (fun d => decide (slide r a < d.post ∧ d.post ≤ slide r b)) =
      (p.steps.filter (fun d => decide (a < d.post ∧ d.post ≤ b))).map (PanelShift.entry r) := by
    simp only [List.filter_map,Function.comp_def,PanelShift.entry,(slide_strict r).lt_iff_lt,slide_le]
  rw [History.restrict,carry_site]
  exact congrArg (History.mk _ _ _) h

lemma carry_bound {v t r : ℝ} {p : History} (h : BarrierAtMost v t p) :
    BarrierAtMost v t (carry r p) := by
  refine ⟨h.1,?_⟩
  intro c d hc hd hcd
  have he := carry_restrict r p (slide (-r) c) (slide (-r) d)
  rw [slide_undo,slide_undo] at he
  rw [he,Slab.carry_cost]
  exact h.2 _ _ (carry_on hc) (carry_on hd) (slide_le.mpr hcd)

lemma carry_joined {X Y : AxisZ} {a b s v t : ℝ} {A B J : Set ℤ}
    (h : ∀ r ∈ Ico 0 s, ∀ z, Launch X (a+r) z ↔ Launch Y (b+r) z)
    (hit : Repetition.JoinedIn v a s t A B J X) :
    Repetition.JoinedIn v b s t A B J Y := by
  obtain ⟨p,hp,h₁,h₂,h₃,h₄⟩ := hit
  refine ⟨_,TiltedPanel.move_panel h hp,h₁,?_,?_,carry_bound h₄⟩
  · rwa [Slab.carry_finish]
  · intro c hc
    have hsite := carry_site (b-a) p (slide (-(b-a)) c)
    rw [slide_undo] at hsite
    rw [hsite]
    exact h₃ _ (carry_on hc)

theorem axis_repeated {S : Scales} {g : ℝ → ℝ} (paths : UprightPaths.{u})
    (hs : S.Physical g) (hr : RepeatedBarriers.{u} S (g 0))
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → AxisZ} (hw : Slab.World P f) : AxisRepeated P f S (g 0) := by
  intro k hk
  obtain ⟨C,hC,hrep⟩ := hr k hk
  refine ⟨C,hC,?_⟩
  intro η D D' ε hη hD hD' hε
  obtain ⟨s₁,hs₁,h⟩ := hrep η D D' ε hη hD.le (hD.le.trans hD') hε
  refine ⟨s₁,hs₁,?_⟩
  intro s hss a z A B J hnA hnB hA hB hJ hAJ hBJ hwJ
  have hsp := hs.t₀_pos.trans_le (hs₁.trans hss)
  obtain ⟨N,hn,ha⟩ := hw.window paths (a+s)
  have hpanel : panel 0 1 s (before (-s)) (before (-s+s)) := by
    have h₀ : 0 ≤ s.toNNReal := bot_le
    have h₁ := Anchor.span_pre h₀
    have he : Anchor.pre s.toNNReal = before (-s) := by
      change before (-↑s.toNNReal) = _
      rw [Real.coe_toNNReal _ hsp.le]
    rw [he] at h₁
    simpa [panel,Anchor.pre] using h₁
  have match_test (t : ℝ) (K : Set ℤ) :
      ∀ᵐ ω ∂P, Repetition.JoinedIn (g 0) a s t A B K (f ω) ↔
        BarrierLink (g 0) t (before (-s)) (before (-s+s)) A B K (N ω) := by
    filter_upwards [ha] with ω hω
    have he : ∀ r ∈ Ico 0 s, ∀ z', Launch (f ω) (a+r) z' ↔
        Launch (Anchor.axis (N ω)) (-s+r) z' := by
      intro r hr z'
      have eq := hω.2 (-s+r) (by linarith [hr.2]) z'
      rw [show -s+r+(a+s) = a+r by ring] at eq
      exact eq.symm
    exact ⟨carry_joined he,carry_joined fun r hh z' => (he r hh z').symm⟩
  have ht := (h s hss 0 _ _ hpanel z A B J hnA hnB hA hB hJ hAJ hBJ hwJ Ω P N hn).2.2
  refine le_trans (le_of_eq (measureReal_congr ?_)) (ht.trans (le_of_eq ?_))
  · filter_upwards [match_test (C*(η*S.B s)) univ] with ω hω
    exact not_congr ((Repetition.joined_univ _ _ _ _ _ _ _).symm.trans hω)
  · congr 2
    apply measureReal_congr
    filter_upwards [match_test (η*S.B s) J] with ω hω
    exact not_congr hω.symm

end TetrominoDeposition.Sh.Upright.Forcing
