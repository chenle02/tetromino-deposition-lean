/- Le Chen. R4. Nested tests. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Refill.Marking
public import TetrominoDeposition.Sh.Refill.Separated
public import TetrominoDeposition.Sh.Refill.Tree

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

namespace Watch
open AnchorTestCount

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {S : Scales} {g : ℝ → ℝ} {s : Schedule} {d : Data}
  {ρ ζ τ K q σ γ t b₀ : ℝ} {i j k : ℕ} {z y : Cut}

lemma track {G E F : Family} (a : Kernel P N)
    (hs : S.Physical g) (hN : Clocks P N) (hr : Room S d ρ t)
    (hd : Regime S ρ ζ d) (hg : γ ≤ 1) (hσ : 2*γ ≤ σ) (h : s.Separated S γ k)
    (hF : BadAt P N s S d ρ τ σ F) (hE : CountsAt P N s S d ρ K G E) (b₀ : ℝ) :
    ∀ᵐ ω ∂P, s.tracked S P N d ρ b₀ γ k (first a s S d E) (child a s S d E F) ω := by
  filter_upwards [simultaneous a hF hE] with ω ha
  intro o ho p hw j hj hl hf
  have hz := in_mesh (r := radius j) hd ho
  obtain ⟨ha₁,ha₂⟩ := ha j hj _ hz
  constructor
  · obtain ⟨H,hH,hp,hx⟩ := section_hit hs hN hr hd hE ho hj hl
    refine ha₁ H hH hp ?_
    intro y hy
    obtain ⟨n,hn,hf',_⟩ := hx y hy
    exact ⟨n,hn,hf'⟩
  · intro i hi hl' hij
    have hi' := in_mesh (r := radius i) hd ho
    obtain ⟨hsub,hbad⟩ := h.pair hs hg hσ (hr i hi).2.1 hij hw hl.1 hl'.1 hf
    let z := centre S o (radius j)
    let y := centre S o (radius i)
    have hin : sub (Q s S d j z) (Q s S d i y) := fun _ _ => hsub _ _
    change 1 ≤ child a s S d E F j z i y ω
    rw [child,ite_eq_left hin]
    obtain ⟨H,hH,hp,hx⟩ := section_hit hs hN hr hd hE ho hi hl'
    refine ha₂ i hi y hi' H hH hp ?_
    intro w hw'
    obtain ⟨n,hn,hn',hk⟩ := hx w hw'
    exact ⟨n,⟨((hF.data j hj z hz).1 n hn'.1).mpr (hbad n hn'.1 hk),hn⟩,hn'⟩

lemma monitor (s : Schedule) (hs : S.Physical g) (hρ : ρ ∈ Ioo 0 (1/2))
    (hz : ζ ≤ ρ) (b₀ : ℝ) (ha : AnchorCount.{u}) (hl : AnchorTestCount.Law.{u} S s.v)
    (hv : AnchorCylinder.Inside.{u} S) : s.monitor.{u} S ρ ζ b₀ := by
  intro q hq
  obtain ⟨K,t,hK,ht,h⟩ := tests hs s hl
  obtain ⟨τ,hτ,hq'⟩ := Weights.tolerance hK hq
  obtain ⟨σ,r,hσ,_,hbad⟩ := hv s.D τ (s.w/20) s.margin hτ (by linarith [s.width])
  obtain ⟨γ,k,hγ,hγ',hσ',hk,hsep⟩ := s.separated hs hσ
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp (mesh_room hs hρ hz (max t r))
  refine ⟨γ,2*(1+K),k,max 1 n₀,hγ,by positivity,hk,le_max_left _ _,?_⟩
  intro Ω _ P _ N hN d hn hd
  have hr := h₀ d.n ((max_le_iff.mp hn).2) d rfl hd
  have ht' : Room S d ρ t := fun j hj => ⟨(max_le_iff.mp (hr j hj).1).1,(hr j hj).2⟩
  have hr' : Room S d ρ r := fun j hj => ⟨(max_le_iff.mp (hr j hj).1).2,(hr j hj).2⟩
  obtain ⟨G,E,hE⟩ := h Ω P N hN d ρ ht'
  obtain ⟨F,hm,hf⟩ := interior_grid hN hr' hbad
  have hF : BadAt P N s S d ρ τ σ F := ⟨hm,hf⟩
  obtain ⟨a⟩ := kernel (ha.1 Ω P N hN)
  exact ⟨_,_,_,nested a hs hN hr hF hE hK hτ hq hq' k,
    track a hs hN hr hd hγ' hσ' hsep hF hE b₀⟩

end Watch

end TetrominoDeposition.Sh.Refill
