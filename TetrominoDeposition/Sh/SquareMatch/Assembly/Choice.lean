/- Le Chen. The shell, window and meeting parameters of Chapter 20. -/
module

public import TetrominoDeposition.Sh.SquareMatch.Assembly.Design

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.SquareMatch.Build

open Shells Exchange Graphical
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies)
open Cuts (Data)

universe u

/-- R4 still holds after lowering each of the two tolerances. -/
lemma reduce_most {S : Scales} {g : ℝ → ℝ} (hS : S.Physical g)
    {ρ D ξ ξ' a b w : ℝ} {d : Data} {m : Counts} {o : Cut}
    (ha : a ≤ ξ) (hb : b ≤ ξ')
    (h : Refill.Most ρ d.n (1/50) fun j => Refill.Tests S d m o (radius j) D ξ ξ' w) :
    Refill.Most ρ d.n (1/50) fun j => Refill.Tests S d m o (radius j) D a b w := by
  refine ⟨h.1,le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) h.2⟩
  intro j hj
  obtain ⟨hj,hbad⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hj,fun ht => hbad (restrict_tests
    (hS.pos _ (by unfold radius; positivity)).le ha hb ht)⟩

/-- Choose the threshold Z before the path constants, and the dyadic h
after the two tolerances and the finite list of tests. -/
theorem select {S : Scales} {g : ℝ → ℝ} {M : Swap.Space}
    (hg : Cuts.Speed.{u} g) (hS : S.Physical g) (hM : M.Law)
    {b₀ ρ ζ a : ℝ} (hr : ρ ∈ Ioo 0 (1/2))
    (sh : TwoCopyShells.{u}) (hm : Matching M S (g 0))
    (meet : Refill.Meetings.{u} S ρ ζ b₀) :
    ∃ B F, Swap.Setup S b₀ ρ ζ a M B ∧ Chosen.{u} B F M (g 0) := by
  obtain ⟨σ,hσ,H⟩ := sh g S hg hS M hM (1-ρ/2) (1-ρ/4) 6
    (by linarith [hr.2]) (by linarith [hr.1]) (by linarith [hr.1])
  obtain ⟨U,G,hl,he,hr',hf,hG,hP⟩ := H σ hσ le_rfl
  obtain ⟨Z,K,hZ,hK,hf'⟩ := hf (1/100) 20 (by norm_num) (by norm_num)
  obtain ⟨E,hE⟩ := path_bounds (S := S) hP hZ
  obtain ⟨D₀,D,hD₀,hD',hD⟩ := hm E
  have hD1 := hD₀.trans hD'
  obtain ⟨x,hx,Hx⟩ := meet D₀ (1/50) hD₀ (by constructor <;> norm_num)
  let ξ := min x 1
  have hξ : 0 < ξ := lt_min hx one_pos
  obtain ⟨w,hw,Hw⟩ := hD D le_rfl ξ hξ (min_le_right _ _)
  obtain ⟨y,C,c,n₀,hy,_,hC,hc,hn,Hn⟩ := Hx w hw.1
  let ξ' := min y ξ
  obtain ⟨Φ,h₀,hΦ,h0,H0⟩ := Hw ξ' (lt_min hy hξ) (min_le_right _ _)
  obtain ⟨h₁,h1,H1⟩ := hE Φ hΦ
  obtain ⟨e,he'⟩ := exists_pow_lt_of_lt_one (lt_min h0.1 h1) (by norm_num : (1/2 : ℝ) < 1)
  let h : ℝ := 1/2^e
  have hh : h < min h₀ h₁ := by simpa only [div_pow,one_pow] using he'
  have hh0 : 0 < h := by unfold h; positivity
  obtain ⟨τ,hτ,ho,hc'⟩ := H0 h hh0 (lt_min_iff.mp hh).1.le
  let B : Swap.Setting := ⟨S,b₀,ρ,ζ,a,D,w,h,U,σ,Z⟩
  let F : Design := ⟨E,Φ,G D,D₀,ξ,ξ',τ⟩
  have geo : B.Geometry :=
    ⟨hD1,hw,⟨hh0,(lt_min_iff.mp hh).1.trans h0.2⟩,⟨e,rfl⟩,hσ,hZ⟩
  have shell : B.ShellInput M := by
    refine ⟨hl,he,hr',hf,K,hK,?_⟩
    exact (tendsto_natCast_atTop_atTop.eventually hf').mono fun n hn' =>
      (hn' Z le_rfl D hD1).2
  refine ⟨B,F,⟨rfl,rfl,rfl,rfl,rfl,hM,geo,shell⟩,
    hτ,hG D hD1,?_,?_,ho,hc'⟩
  · exact (H1 h hh0 (lt_min_iff.mp hh).2.le).mono fun _ htest => htest D hD1
  · refine ⟨C,c,n₀,hC,hc,hn,fun Ω _ P _ N hN d hd hd' => ?_⟩
    obtain ⟨E',h₁',h₂'⟩ := Hn Ω P N hN d hd hd'
    exact ⟨E',h₁',fun ω hω o h' he'' =>
      reduce_most hS (min_le_left x 1) (min_le_left y ξ) (h₂' ω hω o h' he'')⟩

end TetrominoDeposition.Sh.SquareMatch.Build
