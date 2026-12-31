/-
Le Chen. Square IV.2. Choose all shape and scale parameters before the size of the system and
the individual realizations. Book, Chapter 20. The parameter selection follows
Shells.Variables.Assemble.
-/
module

public import TetrominoDeposition.Sh.AnchorShells.Range
public import TetrominoDeposition.Sh.AnchorShells.Slabs
public import TetrominoDeposition.Sh.AnchorShells.Reader
public import TetrominoDeposition.Shells.CuttingPlanarity.Closure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables.Square

open Cell (Copies RecordZ)
open Graphical (Clocks Counts)
open Sh.AnchorShell (halfLaw half_prob)

def Usable (S : Scales) (v : ℝ) (U : Readers) (G : Set Copies) (ρ d P : ℝ) : Prop :=
  ∀ Z, 1 ≤ Z → ∃ (D : Setup) (σ : ℝ), D.S = S ∧ D.v = v ∧ Sustained D σ d P ∧
    ∀ j (z : Copies), RegularAxis z.1 → (∀ I, Clear I z.1) → z ∈ G → z ∈ good U ρ Z 1 j →
      Active D j z.1

/-- The full-measure set G records success at some threshold for each
shell. The actual threshold Z and all spatial budgets are still free. -/
structure Estimates (Q : Measure RecordZ) (S : Scales) (v d P ρ : ℝ)
    (U : Readers) (G : Set Copies) : Prop where
  pos : 0 < ρ
  meas : ∀ I j, Measurable (U 1 I j)
  tail : Exponential (pairLaw Q) U
  measurable : MeasurableSet G
  full : ∀ᵐ z ∂pairLaw Q, z ∈ G
  paths : Usable S v U G ρ d P

open Cell (AxisZ Copies RecordZ)
variable {X : AxisZ} {j N m : ℕ} {S : Scales} {V : ℝ → ℝ} {F : Shape}
  {D : Setup} {B₀ J σ L ρ ε M U A H K C Z gap n d e P t T : ℝ}

variable {Q : Measure RecordZ} {E : Tests}

lemma Action.increase {v q L' : ℝ} (h : Action S F v ε q L N j X) (hl : L ≤ L') :
    Action S F v ε q L' N j X :=
  ⟨h.cut,fun _ _ t a => h.lower _ _ (hl.trans t) (hl.trans a),
    fun _ _ t a => h.upper _ _ (hl.trans t) (hl.trans a)⟩

lemma usable_of_slab (s : S.Physical V) (f : F.Valid S V B₀) (sym : ∀ x, V (-x) = V x)
    (he : Supplied Q S (V 0) F ε C m E)
    (cut : ∀ X, RegularAxis X → Cutting X) (hd : 0 < d)
    (hB : 1 < B₀) (hj : 2 ≤ J) (ratio : B₀ * (S.R * J^S.b)^2 ≤ J/4)
    (hε : 0 < ε) (hε' : ε < 1/4) (tol : 20*J*ε ≤ 1) (P : ℝ) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      Usable S (V 0) (reader E) (passes E) ρ d P := by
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
  intro j z hr hc hz hg
  exact (run j _ (windows_of_passes he hr hc hz hg)).increase (hL L' le_rfl).1

universe u

theorem prepare {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : Ω → Counts}
    (input : Sh.AnchorSlabCosts.{u}) (hg : Sh.Cuts.Speed.{u} V) (hs : S.Physical V)
    (hN : Clocks μ N) (hd : 0 < d) (P : ℝ) :
    ∃ ρ U G, Estimates (halfLaw μ N) S (V 0) d P ρ U G := by
  have := half_prob hN
  obtain ⟨B₀,hB,h⟩ := line_costs input hg hs hN
  obtain ⟨J,hj,hJ⟩ := large_J hs B₀
  obtain ⟨ε,hε,hε',ht⟩ := small_eps hj
  obtain ⟨F,hF,hcost⟩ := h ε hε hε'
  obtain ⟨C,m,E,he⟩ := supply hcost
  obtain ⟨ρ,hρ,run⟩ := usable_of_slab hs hF (input V S hg hs).1 he
    (fun X hx => (cuttingPlanarity X hx).1) hd hB hj hJ hε hε' ht P
  exact ⟨ρ,reader E,passes E,hρ,reader_meas he 1,reader_exponential he,
    passes_meas he,passes_ae he,run ρ hρ le_rfl⟩

end TetrominoDeposition.Shells.Variables.Square
