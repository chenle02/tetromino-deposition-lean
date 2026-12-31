/-
Le Chen. T:sh-order, I14c, the input of J2. The order of the constants:
the bounds of IV.2, the lines, the boxes, the slacks, the width, the tests
and last the return time.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Input.Design
public import TetrominoDeposition.Sh.UprightMatch.Input.Tests
public import TetrominoDeposition.Sh.UprightMatch.Input.Shells

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.Upright.Matching.Build

open Shells Exchange Graphical
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies Tag fillAt)
open Upright.Cuts (Data eta)

universe u

theorem select {S : Scales} {g : ℝ → ℝ} {M : Swap.Space} (hS : S.Physical g) (hM : M.Law)
    (sh : Swaps.Estimates.{u} S (g 0)) (hl : LineData S (g 0)) (he : Equality S (g 0))
    {b₀ ρ ζ a : ℝ} (hr : ρ ∈ Ioo 0 (1/2)) (meet : Refill.Meetings.{u} S ρ ζ b₀) :
    ∃ B F, B.S = S ∧ B.b₀ = b₀ ∧ B.ρ = ρ ∧ B.ζ = ζ ∧ B.a = a ∧ B.Geometry ∧ B.ShellInput M ∧
      Chosen.{u} B F M (g 0) := by
  obtain ⟨σ,hσ,H⟩ := sh (1-ρ/2) (1-ρ/4) 6
    (by linarith [hr.2]) (by linarith [hr.1]) (by linarith [hr.1])
  obtain ⟨U,G,law,hP⟩ := H σ hσ le_rfl
  obtain ⟨hloc,hexp,hrare,hf,hG⟩ := shells_at law hM
  obtain ⟨Z,K,hZ,hK,hf'⟩ := hf (1/100) 20 (by norm_num) (by norm_num)
  obtain ⟨E,hE⟩ := path_bounds (S := S) hP hZ
  obtain ⟨Dc,D₁,hDc,hD₁,Hl⟩ := hl E
  obtain ⟨A₀,hA₀,He⟩ := he E Dc hDc
  let D₀ := max A₀ D₁
  have h₀ : 1 ≤ D₀ := hA₀.trans (le_max_left _ _)
  obtain ⟨D,hD,hD',He⟩ := He D₀ (le_max_left _ _)
  have hD1 := h₀.trans hD'
  obtain ⟨Hc,hHc,He⟩ := He D le_rfl
  obtain ⟨x,hx,Hx⟩ := meet D₀ (1/50) h₀ (by constructor <;> norm_num)
  let ξ := min x 1
  have hξ : ξ ∈ Ioc 0 1 := ⟨lt_min hx one_pos,min_le_right _ _⟩
  obtain ⟨δ,hδ,Hl⟩ := Hl D₀ (le_max_right _ _) ξ hξ
  obtain ⟨w,hw,Hw⟩ := He Hc le_rfl ξ hξ δ hδ
  obtain ⟨y,C,c,n₀,hy,_,hC,hc,hn,Hn⟩ := Hx w hw.1
  let ξ' := min y ξ
  obtain ⟨Φ,ε,h₀',e₀,hΦ,hε,h0,he0,H0⟩ := Hw ξ' ⟨lt_min hy hξ.1,min_le_right _ _⟩
  obtain ⟨Φ',τ',r',hΦ',hτ',hr',Hl⟩ := Hl ε hε
  obtain ⟨h₁,h1,H1⟩ := hE (Φ ∪ Φ') fun φ hφ => (Finset.mem_union.mp hφ).elim (hΦ φ) (hΦ' φ)
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (lt_min h0.1 h1) (by norm_num : (1/2 : ℝ) < 1)
  let h : ℝ := 1/2^k
  have hh : h < min h₀' h₁ := by simpa only [div_pow,one_pow] using hk
  have hh0 : 0 < h := by unfold h; positivity
  have hh16 : h < 1/16 := (lt_min_iff.mp hh).1.trans h0.2
  obtain ⟨τ,r₀,hτ,hr₀,H0⟩ := H0 h ⟨hh0,(lt_min_iff.mp hh).1.le⟩ e₀ ⟨he0.1,le_rfl⟩
  let B : Swap.Setting := ⟨S,b₀,ρ,ζ,a,D,w,h,U,σ,Z⟩
  let F : Design := ⟨E,Φ ∪ Φ',G D,Dc,D₀,Hc,ξ,ξ',δ,ε,e₀,min τ τ'⟩
  have geo : B.Geometry := ⟨hD1,hw,⟨hh0,hh16⟩,⟨k,rfl⟩,hσ,hZ⟩
  have shell : B.ShellInput M := by
    refine ⟨hloc,hexp,hrare,hf,K,hK,?_⟩
    exact (tendsto_natCast_atTop_atTop.eventually hf').mono fun n hn' =>
      (hn' Z le_rfl D hD1).2
  refine ⟨B,F,rfl,rfl,rfl,rfl,rfl,geo,shell,lt_min hτ hτ',hG D hD1,?_,?_,?_,
    hDc,hD,hδ,hHc,he0⟩
  · exact (H1 h hh0 (lt_min_iff.mp hh).2.le).mono fun _ htest => htest D hD1
  · refine ⟨C,c,n₀,hC,hc,hn,fun Ω _ P _ N hN d hd hd' => ?_⟩
    obtain ⟨E',h₁',h₂'⟩ := Hn Ω P N hN d hd hd'
    exact ⟨E',h₁',fun ω hω o h' hq hp =>
      reduce_most hS (min_le_left x 1) (min_le_left y ξ) (h₂' ω hω o h' hq hp)⟩
  · refine ⟨max (max r₀ r') 1,hr₀.trans ((le_max_left _ _).trans (le_max_left _ _)),
      fun r hrr => ?_⟩
    have hr0 : 0 < r := zero_lt_one.trans_le ((le_max_right _ _).trans hrr)
    have hB := (hS.pos r hr0).le
    have hW : 0 ≤ S.W r := (hS.W_pos hr0).le
    have r1 := ((le_max_left r₀ r').trans (le_max_left _ 1)).trans hrr
    have r2 := ((le_max_right r₀ r').trans (le_max_left _ 1)).trans hrr
    refine ⟨fun L R X d m o p q hp hs hR hWt hT => ?_,?_⟩
    · obtain ⟨g1,g2,g3⟩ := Hl r r2 h ⟨hh0,hh16⟩ L R ξ' w X d m o p q
        (passes_mono Finset.subset_union_right hp) hs
        (ready_mono (min_le_right _ _) hB hW hR) hWt hT
      exact ⟨g1,g2,g3⟩
    · obtain ⟨o1,o2⟩ := H0 r r1
      exact more_tests (q := ⟨E,Φ,Dc,D₀,D,Hc,ξ,ξ',w,δ,ε,h,e₀,τ⟩)
        Finset.subset_union_left (min_le_left _ _) hB hW o1 o2

end TetrominoDeposition.Sh.Upright.Matching.Build
