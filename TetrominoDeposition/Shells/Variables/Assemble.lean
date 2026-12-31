/-
Le Chen. Fix all exponents before choosing the window and observation constants. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Variables.Simultaneous

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ Copies RecordZ)
variable {X : AxisZ} {j N m : ℕ} {S : Scales} {V : ℝ → ℝ} {F : Shape}
  {D : Setup} {B₀ J σ L ρ ε M U A H K C Z gap n d e P t T : ℝ}

variable {Q : Measure RecordZ} {E : Tests}

lemma Action.increase {v q L' : ℝ} (h : Action S F v ε q L N j X) (hl : L ≤ L') :
    Action S F v ε q L' N j X :=
  ⟨h.cut,fun _ _ t a => h.lower _ _ (hl.trans t) (hl.trans a),
    fun _ _ t a => h.upper _ _ (hl.trans t) (hl.trans a)⟩

/-- The assignment word does not appear in the size threshold. -/
lemma usable_of_slab (s : S.Physical V) (f : F.Valid S V B₀) (sym : ∀ x, V (-x) = V x)
    (he : Supplied Q S (V 0) F ε C m E)
    (cut : ∀ X, RegularAxis X → Cutting X) (hd : 0 < d)
    (hB : 1 < B₀) (hj : 2 ≤ J) (ratio : B₀ * (S.R * J^S.b)^2 ≤ J/4)
    (hε : 0 < ε) (hε' : ε < 1/4) (tol : 20*J*ε ≤ 1) (P : ℝ) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      Usable S (V 0) (reader S.B E) (support S.B E) ρ d P := by
  obtain ⟨σ,hσ,hσ',pay,cone,hj'⟩ := small_sigma s hj (expense F)
  obtain ⟨N,hn,hk,hγ,room,power⟩ := large_N s hd hσ (expense F) P
  obtain ⟨ρ₀,hρ₀,slowly⟩ := small_rho m (N+1)
  refine ⟨ρ₀,hρ₀,?_⟩
  intro ρ hρ hρ' Z hZ
  obtain ⟨L,_,run⟩ := action_of_windows s f he.degree hn hγ hρ hZ
    (slowly ρ hρ hρ') he.one hε.le (by linarith only [hε']) cut (V 0)
  obtain ⟨L',hL⟩ := eventually_atTop.mp ((eventually_ge_atTop L).and
    ((eventually_ge_atTop S.t₀).and (f.linear.and (f.polynomial.and
      (s.grow.eventually (eventually_ge_atTop (1:ℝ)))))))
  let D : Setup := ⟨S,V,F,B₀,J,ε,L',N,s,f,sym,hB,hj,ratio,hε,tol,hk,(hL L' le_rfl).2.1,
    fun t ht => (hL t ht).2.2.1,fun t ht => (hL t ht).2.2.2.1,fun t ht => (hL t ht).2.2.2.2⟩
  refine ⟨D,σ,rfl,rfl,⟨⟨hσ,hσ',pay,room,hj'⟩,power,power_cone s f cone⟩,?_⟩
  intro R hR j z hz hg w i
  exact (run j _ (fun I => assigned_windows s he hR hz hg I w i)).increase (hL L' le_rfl).1

end TetrominoDeposition.Shells.Variables
