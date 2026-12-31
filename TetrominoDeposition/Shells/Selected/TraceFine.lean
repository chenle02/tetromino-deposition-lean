/-
Le Chen. On fine enough meshes disjoint histories occupy disjoint sets on each strip.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.TraceStrip
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Diameter (meshLeft meshRight mesh_span mesh_faces Visible Probe probe probe_read
  probe_pair slab_on)

variable {m n : ℕ} {site : Fin m → ℤ} {r : Fin m → ℝ} {right : Bool}
  {T v a t L : ℝ} {X Y : AxisZ} {p q : History} {D : Fin n → Finset ℤ}

lemma trace_action {b c : Layer} (h : p.Apart q none)
    (hu : ∀ d, IsLayer none d → d ∈ Icc b c → p.On none d ∧ q.On none d)
    {i j : Layer} (_hi : IsLayer none i) (hj : IsLayer none j)
    (h₁ : i ∈ Icc b c) (h₂ : j ∈ Icc b c) (he : p.site i = q.site j) :
    ∃ d ∈ p.steps, d.post ∈ Icc b c := by
  by_contra! hn
  obtain ⟨hp,hq⟩ := hu j hj h₂
  exact h j ⟨hp,hq,(trace_idle h₂ hn).symm.trans ((trace_idle h₁ hn).trans he)⟩

lemma fine_actions (hX : RegularAxis X) (hp : p.Valid X none) (hq : q.Valid X none)
    (h : p.Apart q none) (t : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ d ∈ p.steps, ∀ e ∈ q.steps,
      t / n < |time d.post - time e.post| := by
  classical
  suffices H : ∀ᶠ n : ℕ in atTop, ∀ d ∈ p.steps.toFinset, ∀ e ∈ q.steps.toFinset,
      t / n < |time d.post - time e.post| by simpa only [List.mem_toFinset] using H
  refine (eventually_all_finset _).mpr fun d hd => (eventually_all_finset _).mpr fun e he =>
    (tendsto_const_div_atTop_nhds_zero_nat t).eventually (gt_mem_nhds ?_)
  exact abs_pos.mpr (sub_ne_zero.mpr (apart_times hX hp hq h d e
    (List.mem_toFinset.mp hd) (List.mem_toFinset.mp he)))

lemma trace_separated (hp : slab a t X p) (hq : slab 0 T X q) (h : p.Apart q none)
    (ha : 0 ≤ a) (hT : a+t ≤ T) (hL : 0 ≤ L) (ht : (n:ℝ)*L = t)
    (hf : ∀ d ∈ p.steps, ∀ e ∈ q.steps, L < |time d.post - time e.post|)
    (hd : Trace a L D q) (u : ℝ) (hu : u ∈ Ioc a (a+t)) :
    OffTrace a L D u (p.site (before u)) := by
  obtain ⟨j,hj⟩ := strip_locate ht hu
  refine ⟨j,hj,fun hm => ?_⟩
  obtain ⟨c,hc,he⟩ := (hd _ _).mp hm
  have h₀ := strip_before hj
  have hin (b : Layer) (hb : IsLayer none b)
      (hh : b ∈ Icc (meshLeft a L j) (meshRight a L j)) :
      p.On none b ∧ q.On none b :=
    ⟨(slab_on hp).mpr ⟨hb,trace_inside hL ht j hh⟩,
      (slab_on hq).mpr ⟨hb,inner_band ha hT (trace_inside hL ht j hh)⟩⟩
  obtain ⟨d,hd,hd'⟩ := trace_action h hin h₀.1 hc.1 h₀.2 hc.2 he.symm
  have h' : q.Apart p none := fun b ⟨h₁,h₂,hs⟩ => h b ⟨h₂,h₁,hs.symm⟩
  obtain ⟨e,he,he'⟩ := trace_action h' (fun b hb hl => (hin b hb hl).symm)
    hc.1 h₀.1 hc.2 h₀.2 he
  exact (hf d hd e he).not_ge (strip_time hd' he')

end TetrominoDeposition.Shells.Selected
