/-
Le Chen. T:sh-order, I10g, P:sh-bar-count IV.2. Book, Chapter 20. Fixing the exponents
before the window constants. Adapted from Shells.Variables, modules Simultaneous, Assemble.
-/
module

public import TetrominoDeposition.Sh.UprightShellsProofReturns

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables.BarSwap

section Simultaneous

open Cell (AxisZ Copies RecordZ)
variable {X : AxisZ} {j N m : ℕ} {S : Scales} {V : ℝ → ℝ} {F : Shape}
  {D : Setup} {B₀ J σ L ρ ε M U A H K C Z gap n d e P t T : ℝ}

def OnSupport (D : Setup) (U : Readers) (G : ℝ → Set Copies) (ρ Z : ℝ) :=
  ∀ R, 1 ≤ R → ∀ j, ∀ z ∈ G R, z ∈ good U ρ Z R j → ∀ L : List ℕ,
    ∀ i, Active D j (side i (assign D.S.B R L z))

def Usable (S : Scales) (v : ℝ) (U : Readers) (G : ℝ → Set Copies) (ρ d P : ℝ) :=
  ∀ Z, 1 ≤ Z → ∃ (D : Setup) (σ : ℝ), D.S = S ∧ D.v = v ∧
    Sustained D σ d P ∧ OnSupport D U G ρ Z

theorem Usable.paths {U : Readers} {G : ℝ → Set Copies} {v : ℝ}
    (us : Usable S v U G ρ d P) (hd : 0 < d) (e : ℝ) : Sh.Upright.Swaps.PathBounds S.B v U G ρ d e P := by
  intro Z H gap hZ hh hg
  obtain ⟨D,σ,rfl,rfl,s,base⟩ := us Z hZ
  obtain ⟨R,C,h₁,h₂⟩ := constants D hh hg
  refine ⟨account D (R*C),D.k+2,one_le_pow₀ h₁,?_⟩
  intro K A hk ha
  obtain ⟨w,m,ma⟩ := h₂ K A hk ha
  intro L η hη
  obtain ⟨δ,tol⟩ := accuracy s.toTuning m w hη
  have he : L = account D (R*(1+K+A)*C) := polynomial_eq _ _ _ _ _
  refine ⟨δ,tol.res.pos,?_,?_⟩
  · rw [he]
    filter_upwards [Sustained.eventual s hd m tol.res.pos tol.res.one] with n hn
    intro b hb j hj _ z hz goodz L' _ i o
    exact Bounds.all_paths w (hn j hj _ (base b hb j z hz goodz L' i)) tol ma o
  · intro h ht ht'
    filter_upwards [Sustained.eventual s hd m ht (ht'.trans tol.res.one)] with n hn
    intro b hb j hj _ z hz goodz L' _ i o
    exact (hn j hj _ (base b hb j z hz goodz L' i)).returns w.km ht' hη tol.bill tol.back o

end Simultaneous

section Assemble

open Cell (AxisZ Copies RecordZ)
variable {X : AxisZ} {j N m : ℕ} {S : Scales} {V : ℝ → ℝ} {F : Shape}
  {D : Setup} {B₀ J σ L ρ ε M U A H K C Z gap n d e P t T : ℝ}

variable {E : Tests}

lemma Action.increase {v q L' : ℝ} (h : Action S F v ε q L N j X) (hl : L ≤ L') :
    Action S F v ε q L' N j X :=
  ⟨h.cut,fun _ _ t a => h.lower _ _ (hl.trans t) (hl.trans a),
    fun _ _ t a => h.upper _ _ (hl.trans t) (hl.trans a)⟩

/-- The assignment word does not appear in the size threshold. -/
lemma usable_of_slab (s : S.Physical V) (f : F.Valid S V B₀) (sym : ∀ x, V (-x) = V x)
    (hc : 1 ≤ C) (hm : 1 ≤ m)
    (cut : ∀ X, RegularAxis X → Cutting X) (hd : 0 < d)
    (hB : 1 < B₀) (hj : 2 ≤ J) (ratio : B₀ * (S.R * J^S.b)^2 ≤ J/4)
    (hε : 0 < ε) (hε' : ε < 1/4) (tol : 20*J*ε ≤ 1) (P : ℝ) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      Usable S (V 0) (reader S.B E) (certified S (V 0) F ε C m E) ρ d P := by
  obtain ⟨σ,hσ,hσ',pay,cone,hj'⟩ := small_sigma s hj (expense F)
  obtain ⟨N,hn,hk,hγ,room,power⟩ := large_N s hd hσ (expense F) P
  obtain ⟨ρ₀,hρ₀,slowly⟩ := small_rho m (N+1)
  refine ⟨ρ₀,hρ₀,?_⟩
  intro ρ hρ hρ' Z hZ
  obtain ⟨L,_,run⟩ := action_of_windows s f hm hn hγ hρ hZ
    (slowly ρ hρ hρ') hc hε.le (by linarith only [hε']) cut (V 0)
  obtain ⟨L',hL⟩ := eventually_atTop.mp ((eventually_ge_atTop L).and
    ((eventually_ge_atTop S.t₀).and (f.linear.and (f.polynomial.and
      (s.grow.eventually (eventually_ge_atTop (1:ℝ)))))))
  let D : Setup := ⟨S,V,F,B₀,J,ε,L',N,s,f,sym,hB,hj,ratio,hε,tol,hk,(hL L' le_rfl).2.1,
    fun t ht => (hL t ht).2.2.1,fun t ht => (hL t ht).2.2.2.1,fun t ht => (hL t ht).2.2.2.2⟩
  refine ⟨D,σ,rfl,rfl,⟨⟨hσ,hσ',pay,room,hj'⟩,power,power_cone s f cone⟩,?_⟩
  intro R hR j z hz hg w i
  exact (run j _ (fun I => assigned_windows s hR hz hg I w i)).increase (hL L' le_rfl).1

end Assemble

end TetrominoDeposition.Shells.Variables.BarSwap
