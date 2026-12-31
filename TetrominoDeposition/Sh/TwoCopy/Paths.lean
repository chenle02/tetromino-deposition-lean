/-
Le Chen. T:sh-order, W1–W3, IV.2 for two copies. Book, Chapter 20. The path bounds in the
form of the statement, after every list of exchanges. Adapted to the square cost from
Sh.UprightShellsProofPaths, which adapts Shells.Variables.{Simultaneous, Assemble}.
-/
module

public import TetrominoDeposition.Sh.TwoCopy.Returns
public import TetrominoDeposition.Sh.TwoCopy.Support
public import TetrominoDeposition.Sh.TwoCopy.FromCostsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables.Square

open Cell (AxisZ Copies RecordZ)

section Convert

variable {X : AxisZ} {p : History} {a c : Layer} {i y : ℤ}
  {v r w b s T K A L R C δ η gap U m h : ℝ}

lemma controlled_square (hc : Cutting X) (hp : p.Valid X none)
    (h : Controlled p none v T R C δ η) : Sh.SquareMatch.Controlled p v T R C δ η := by
  refine ⟨h.1,fun a b ha hb hab ta tb => ?_⟩
  rw [← History.anchorCost_eq (cut_valid hc hp ha hb hab)]
  exact h.2 a b ha hb hab ta tb

lemma bounded_square (hc : Cutting X) (h : BoundedPaths X none v r w b T K A L δ η) :
    Sh.SquareMatch.BoundedPaths X v r w b T K A L δ η := by
  intro p hp ha hb hn
  rw [← History.anchorCost_eq hp]
  obtain ⟨h₁,h₂,h₃⟩ := h p hp ha hb hn
  exact ⟨h₁,h₂,fun hA => controlled_square hc hp (h₃ hA)⟩

lemma least_square :
    Sh.SquareMatch.Least X v a c i y m ↔ Minimum (Endpoints X none a c i y) v m := by
  constructor
  · rintro ⟨⟨p,hp,rfl⟩,h⟩
    refine ⟨⟨p,hp,History.anchorCost_eq hp.1.1 v⟩,fun q hq => ?_⟩
    rw [History.anchorCost_eq hq.1.1]
    exact h ⟨q,hq,rfl⟩
  · rintro ⟨⟨p,hp,rfl⟩,h⟩
    refine ⟨⟨p,hp,History.anchorCost_eq hp.1.1 v⟩,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    rw [← History.anchorCost_eq hq.1.1]
    exact h q hq

lemma connections_square (h : Connections X none v r w b T K gap L δ η) :
    Sh.SquareMatch.Connections X v r w b T K gap L δ η := by
  intro a c i y hp
  obtain ⟨⟨m,hm,hl⟩,hh⟩ := h a c i y hp
  refine ⟨⟨m,least_square.mpr hm,hl⟩,?_⟩
  intro a' c' i' y' hp' h₁ h₂ h₃ h₄ m m' hm hm'
  exact hh a' c' i' y' hp' h₁ h₂ h₃ h₄ m m' (least_square.mp hm) (least_square.mp hm')

lemma ordinary_eq (h : IsLayer none a) : ordinary a = a := by
  rw [ordinary,ite_eq_right]
  rintro rfl
  revert h
  simp [IsLayer,between,before,after]

lemma offered_square (h : Sh.SquareMatch.NearFree X v s p) : Offered X none v s p := by
  obtain ⟨hp,hq⟩ := h
  refine ⟨hp,?_⟩
  rw [ordinary_eq (on_first hp).1,ordinary_eq (on_last hp).1]
  intro q hq' he
  rw [History.anchorCost_eq hp,History.anchorCost_eq hq'.1]
  exact hq q hq' he

lemma long_square (hc : Cutting X) (h : LongPaths X none v r w b T K L δ η U) :
    Sh.SquareMatch.LongPaths X v r w b T K L δ η U :=
  fun p h₁ h₂ h₃ h₄ hf h₅ h₆ =>
    controlled_square hc hf.1 (h p h₁ h₂ h₃ h₄ (offered_square hf) h₅ h₆)

lemma returns_square (hr : Returns X none v r w b K h η) :
    Sh.SquareMatch.Returns X v r w b K h η := by
  intro i hi a c ha hc ta tc
  obtain ⟨p,hp,h₁,h₂⟩ := hr i hi a c ha hc ta tc
  exact ⟨p,hp,by rw [← History.anchorCost_eq hp.1.1]; exact h₁,h₂⟩

end Convert

section Simultaneous

variable {X : AxisZ} {j N m : ℕ} {S : Scales} {V : ℝ → ℝ} {F : Shape}
  {B₀ J σ L ρ ε M U A H K C Z gap n d e P t T : ℝ}

/-- One action bound for both sides of every assigned pair. -/
def Assigned (S : Scales) (v : ℝ) (U : Readers) (G : ℝ → Set Copies) (ρ d P : ℝ) : Prop :=
  ∀ Z, 1 ≤ Z → ∃ (D : Setup) (σ : ℝ), D.S = S ∧ D.v = v ∧ Sustained D σ d P ∧
    ∀ R, 1 ≤ R → ∀ j, ∀ z ∈ G R, z ∈ good U ρ Z R j → ∀ L : List ℕ,
      ∀ i, Active D j (side i (assign D.S.B R L z))

theorem Assigned.paths {U : Readers} {G : ℝ → Set Copies} {v : ℝ}
    (us : Assigned S v U G ρ d P) (hd : 0 < d) (e : ℝ) :
    Sh.SquareMatch.PathBounds S.B v U G ρ d e P := by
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
    filter_upwards [regime_eventual s hd m tol.res.pos tol.res.one] with n hn
    intro b hb j hj _ z hz goodz L' _ i
    have act := base b hb j z hz goodz L' i
    obtain ⟨q₁,q₂,q₃⟩ := Bounds.all_paths w (hn j hj _ act) tol ma none
    exact ⟨bounded_square act.cut q₁,connections_square q₂,long_square act.cut q₃⟩
  · intro h ht ht'
    filter_upwards [regime_eventual s hd m ht (ht'.trans tol.res.one)] with n hn
    intro b hb j hj _ z hz goodz L' _ i
    exact returns_square ((hn j hj _ (base b hb j z hz goodz L' i)).returns
      w.km ht' hη tol.bill tol.back none)

variable {Q : Measure RecordZ} {E : Tests}

/-- The list of exchanges does not enter the size threshold. -/
lemma assigned_of_slab (s : S.Physical V) (f : F.Valid S V B₀) (sym : ∀ x, V (-x) = V x)
    (he : Supplied Q S (V 0) F ε C m E)
    (cut : ∀ X, RegularAxis X → Cutting X) (hd : 0 < d)
    (hB : 1 < B₀) (hj : 2 ≤ J) (ratio : B₀ * (S.R * J^S.b)^2 ≤ J/4)
    (hε : 0 < ε) (hε' : ε < 1/4) (tol : 20*J*ε ≤ 1) (P : ℝ) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      Assigned S (V 0) (Variables.reader S.B E) (support S.B E) ρ d P := by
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

end Simultaneous

end TetrominoDeposition.Shells.Variables.Square
