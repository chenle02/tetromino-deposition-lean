/-
Le Chen. One family of measurable maxima for all lists of centres. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysCost.Independent
public import TetrominoDeposition.Speed.RaysCost.PointMean
public import TetrominoDeposition.Speed.RaysCost.WindowLaw
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Speed.RaysCost

open Graphical Cell Ages Rays

universe v
variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {u ν h T C c : ℝ}

lemma slabs (aff : AffineTails.{v}) {l r : ℝ} (hp : Piece X l r u ν h)
    (htop : Tendsto (D X u) atTop atTop) (hcost : Cost X u ν h) : Slabs X u ν := by
  obtain ⟨C,c,_,hc,htail⟩ := tails aff hp
  obtain ⟨ρ,hρ,hsmall,hvar⟩ := radius X u
  have hneg := point_negative hcost hp.pos htop hc htail
  have hwidth := (htop.const_mul_atTop hρ).eventually (eventually_ge_atTop 1)
  refine ⟨ρ,X.d/8,c/4,Diagram.choiceExpConstant c (C+C) 0,hρ,
    by linarith only [X.d_pos],by linarith only [hc],?_⟩
  filter_upwards [eventually_gt_atTop 0,htop.eventually (eventually_ge_atTop 1),
    hwidth,htail,hneg] with T ht hd hR hb hm
  intro he k _
  have hD : 0 < D X u T := zero_lt_one.trans_le hd
  obtain ⟨F,hF,hi,heq⟩ := independent X u ht k
  let a (i : Fin k) := (k - 1 - i.val : ℕ) * T
  let w (i : Fin k) (j : ℤ) := i.val * T * ν + ρ * j * D X u T
  let I (i : Fin k) (j : ℤ) := window (w i j) (ρ * D X u T)
  have hn (i : Fin k) (j : ℤ) : (I i j).Nonempty := window_ne _ hR
  let B (i : Fin k) (j : ℤ) := readMax X u T (I i j) (hn i j) ∘ F i
  have law (i : Fin k) (j : ℤ) :
      IdentDistrib (B i j) (peak X u T 0 (I i j) (hn i j)) X.law X.law :=
    window_law X u T (a i) _ _ (hF i) (heq.mono fun _ hω => hω i)
  refine ⟨B,fun i j => (read_meas X u T _ _).comp (hF i),?_,?_,?_,?_⟩
  · intro L
    exact hi.comp (fun i => readMax X u T (I i (L i)) (hn i (L i)))
      (fun i => read_meas X u T _ _)
  · exact fun i j => window_exp (hb hd) hp.pos hD hc hsmall hR (w i j) (law i j)
  · intro i j
    exact ⟨(law i j).integrable_iff.mpr (peak_int X u T _ _),
      (law i j).integral_eq.trans_le (window_mean ht.le hD (hm he) hvar hR (w i j))⟩
  · filter_upwards [heq,search_event X.clocks.1] with ω hω hs i j x y q hy hq
    have hy' : y ∈ I i j := mem_window (by unfold w; rw [← sub_sub]; exact hy)
    rw [mul_comm (D X u T), ← div_le_iff₀ hD]
    have hle : q ≤ F i ω y := (hq.le_score hs.1 hs.2).trans_eq (hω i y).symm
    exact (div_le_div_of_nonneg_right (sub_le_sub hle le_rfl) hD.le).trans
      (Finset.le_sup' (fun z => (F i ω z - T * X.speed u) / D X u T) hy')

end TetrominoDeposition.Speed.RaysCost
