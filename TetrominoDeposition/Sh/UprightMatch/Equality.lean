/-
Le Chen. T:sh-order, I14c. The first part of W3 of L:sh-i14: the working windows and the
three arrays, at the constants of the matching proof. Book, Chapter 20. W2 enters by its
proof, not as an input.
-/
module

public import TetrominoDeposition.Sh.UprightMatchedTarget
public import TetrominoDeposition.Sh.UprightMatch.OldWindows
public import TetrominoDeposition.Sh.UprightMatch.Attained

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match
open Cell (AxisZ Copies Tag fillAt)
open Shells Shells.Variables

universe u

lemma onAxis_best (s : System) (X : AxisZ) (J : Bool) :
    Windows.best (onAxis s X) J = Windows.best s J := rfl

variable {E : Bounds} {c : Radii E} {ξ ξ' : ℝ} {f : c.Wide ξ} {g : f.Fine ξ'} {a : g.Last}
  {S : Scales} {v r D h : ℝ}

theorem matches_at (paths : UprightPaths.{u}) (hz : Sizes g S r) (hD : c.D₁ ≤ D) (h1 : ξ ≤ 1)
    (hξ' : 0 < ξ') (h' : ξ' ≤ ξ) (h0 : 0 < h) (hh : h ≤ g.h₀) {q : Matching.Parameters}
    (qE : q.E = E) (qΦ : g.tests D ⊆ q.Φ) (qD₀ : c.D₀ ≤ q.D₀) (qD : q.D = D) (qξ : q.ξ = ξ)
    (qξ' : q.ξ' = ξ') (qw : q.w = f.w) (qh : q.h = h) (qτ : q.τ = a.τ) (qe : q.e ≤ a.e)
    (qH : c.Hc D ≤ q.Hc) {σ : Fin 4 → ℝ} (hσ : ∀ i, 10*q.Hc ≤ σ i) :
    Matching.Matches q S v r σ := by
  intro O L R Z Y F pts hP hC k l t ht V
  have eq := equipped paths hz h1 h' qE qΦ qD₀ qD qξ qh qτ hP
  have A := assignedAt hz h1 h' qE qΦ qD₀ qD qξ qh qτ hP hC qe qH h0 hh ht
  have hr := hz.r_pos
  have hW : 0 ≤ S.W r := zero_le_one.trans hz.one
  subst qE qD qξ qh qξ'
  rw [qw] at eq
  have hV : V = Matching.pair S r q.D q.h f.w := by rw [← qw]
  have hT : ∀ o, AllPass g S v r q.D q.h R
      (assigned S r q.D (fillAt (hole S r q.D q.h) Z F) k l) o := fun o =>
    all_pass (fun o φ hφ => (hC.filled k l).2.2 o φ (qΦ hφ)) hr.le hW o
  have el (i : Fin 4) : chosen S v r (base O Z (owner i k l)) (guide O (owner i k l))
      (O.a (owner i k l)) i =
      joint S v r (base O Z k) (base O Z l) (guide O k) (guide O l) (O.a k) (O.a l) i := by
    fin_cases i <;> rfl
  have hX : Alike t (assigned S r q.D (fillAt (hole S r q.D q.h) Y F) k l) t.axis :=
    ht.2.2.2.2
  have hS := (hP.ready l).slack
  rw [qτ] at hS
  obtain ⟨⟨H1,H2⟩,H3⟩ := A.agree (eq k) (eq l) hz hD h1 h' h0 hh hT hξ'
    (fun i => (mul_le_mul_of_nonneg_left qH (by norm_num)).trans (hσ i))
    (fun i => el i ▸ (eq (owner i k l)).allowed hz h1 h' i)
    (able paths (onAxis_admissible hX ht.1)) hS.1 hS.2
  have hhr : 0 < q.h*r := mul_pos h0 hr
  have h16 : q.h*r ≤ 1/16*r := mul_le_mul_of_nonneg_right (hh.trans g.sixteenth.le) hr.le
  have fit (m : Bool) : q.h*r ≤ (O.system m).cut.1 ∧ q.h*r < (O.system m).rest := by
    obtain ⟨r1,r2,-⟩ := (hP.ready m).room
    exact ⟨show q.h*r ≤ (O.o m).1 by linarith,
      show q.h*r < ((O.d m).H:ℝ)-(O.o m).1 by linarith⟩
  have ft : Windows.Fits (Matching.pair S r q.D q.h f.w) t := by
    refine fits hhr (by rw [ht.2.2.2.1]; exact (fit k).1) ?_
    rw [show t.rest = (O.system k).rest by unfold System.rest; rw [ht.2.1,ht.2.2.2.1]]
    exact (fit k).2
  have fl := fits (S := S) (D := q.D) (w := f.w) hhr (fit l).1 (fit l).2
  rw [hV]
  exact ⟨ft,(onAxis_catches hX).mp H1,finite_arrays (hP.sees l) fl
    ((eq l).compared hz h0 hh) (onAxis_arrays (hP.sees l) hX fl ft H2),H3⟩

/-- W3, its first part, from the finite searches of the bar. -/
theorem equality (paths : UprightPaths.{u}) {G : ℝ → ℝ} (hS : S.Physical G) :
    Matching.Equality S (G 0) := by
  intro E Dc _
  obtain ⟨c⟩ := radii E
  refine ⟨c.D₀,c.one₀,fun D₀ h₀ => ⟨max (max c.D₁ (Dc+4)) D₀,?_,le_max_right _ _,fun D hD => ?_⟩⟩
  · exact (by linarith : Dc+3 < Dc+4).trans_le ((le_max_right _ _).trans (le_max_left _ _))
  have hD₁ : c.D₁ ≤ D := ((le_max_left _ _).trans (le_max_left _ _)).trans hD
  refine ⟨max (c.Hc D) (Dc+2),(by linarith : Dc+1 < Dc+2).trans_le (le_max_right _ _),
    fun Hc hH ξ hξ δ hδ => ?_⟩
  obtain ⟨f⟩ := c.wide hξ.1
  refine ⟨f.w,⟨f.pos,f.quarter⟩,fun ξ' hξ' => ?_⟩
  obtain ⟨g⟩ := f.fine hξ'.1
  obtain ⟨a⟩ := g.last
  obtain ⟨r₁,hr⟩ := sizes g hS
  refine ⟨g.tests D,1,g.h₀,min a.e (δ/40),g.tests_pos hD₁,one_pos,⟨g.posh,g.sixteenth⟩,
    ⟨lt_min a.pose (by linarith [hδ.1]),(min_le_right _ _).trans_lt (by linarith [hδ.1])⟩,
    fun h hh e he => ⟨a.τ,max r₁ S.t₀,a.posτ,le_max_right _ _,fun r hr₀ => ?_⟩⟩
  have hz := hr r ((le_max_left _ _).trans hr₀) ((le_max_right _ _).trans hr₀)
  exact ⟨fun L R X d m o hT hX hO =>
      oldWindows paths hz hD₁ hξ.2 hξ'.2 hh.1 hh.2 hT hX hO,
    fun σ hσ => matches_at (a := a) paths hz hD₁ hξ.2 hξ'.1 hξ'.2 hh.1 hh.2 rfl subset_rfl h₀ rfl
      rfl rfl rfl rfl rfl (he.2.trans (min_le_left _ _)) ((le_max_left _ _).trans hH) hσ⟩

end TetrominoDeposition.Sh.Upright.MatchPort
