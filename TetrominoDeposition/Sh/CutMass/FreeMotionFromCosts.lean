/- Le Chen. B2–B4. Square free motion from III.3 at the actual speed, D. -/
module

public import TetrominoDeposition.Sh.CutMass.Free.Control
public import TetrominoDeposition.Sh.CutMass.Free.Marginal
public import TetrominoDeposition.Shells.Variables.Exponents
@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius)

universe u

namespace Supply

namespace Free

variable {n : Counts} {v C s : ℝ} {a b : Layer} {p : History} {S : Scales}

/-- A free winner tested on pay is a near-minimizer of cost because
all competitors have the same two time layers. -/
lemma near (hp : path n a b p) (h : ∀ q, path n a b q → q.start = p.start →
    pay q ≤ pay p + S.B s) : Near (axis n) a b v (1*S.B s) p := by
  refine ⟨hp,?_⟩
  intro q hq hi
  have hh := h q hq hi
  rw [Sh.SlabCost.cost,Sh.SlabCost.cost,History.duration,History.duration,
    hp.2.1,hp.2.2,hq.2.1,hq.2.2,one_mul]
  linarith

/-- A short prefix can be enlarged to duration H. The starting layer
lies in the enlargement even if the observed end has the same time. -/
lemma prefix_displacement {H : ℝ} (hp : path n a b p) (hh : H ∈ Icc s (time b - time a))
    (hr : Ranges S s C p) {c : Layer} (ha : Span a c) (hb : Span c b)
    (ht : time c - time a ≤ H) : |(p.site c:ℝ)-p.start| ≤ C*S.W H := by
  have h₁ := on_path hp ha.1 (show a ∈ Icc a b from ⟨le_rfl,ha.2.2.1.trans hb.2.2.1⟩)
  have h₂ := on_path hp hb.1 (show c ∈ Icc a b from ⟨ha.2.2.1,hb.2.2.1⟩)
  have hd : H ≤ p.duration := by
    rw [History.duration,hp.2.1,hp.2.2]
    exact hh.2
  obtain ⟨l,r,hl,hr',hl',hr'',he⟩ := Intervals.extend hp.1 h₁ h₂ ht hd
  have hle := ha.2.2.1
  have hx := hr l r hl hr' (hl'.trans (hle.trans hr'')) (hh.1.trans_eq he.symm)
    c a h₂ h₁ ⟨hl'.trans hle,hr''⟩ ⟨hl',hle.trans hr''⟩
  have hat : p.site a = p.start := by rw [← hp.2.1,Shells.Variables.at_first hp.1]
  rwa [hat,he] at hx

end Free

theorem freeMotionFromCosts : FreeMotionFromCosts.{u} := by
  intro slab g S hg hs
  obtain ⟨even,B₀,hB,oneSlab⟩ := slab g S hg hs
  obtain ⟨J,hJ,hr⟩ := Shells.Variables.large_J hs B₀
  obtain ⟨ε,hε,hε',hsmall⟩ := Shells.Variables.small_eps hJ
  obtain ⟨F,C,k,hF,hC,hk,cost⟩ := oneSlab ε ⟨hε,hε'⟩
  obtain ⟨A,p,L,hA,hp,hL,control⟩ :=
    Free.controlled hs hF even hB hJ hr hε hsmall (K := 1) le_rfl hC hk
  have hL' : 1 ≤ L := by
    by_contra! h
    rw [show L = 0 by omega,Nat.cast_zero,zero_mul] at hL
    exact not_lt_of_ge (Nat.cast_nonneg _) hL
  refine ⟨A,p,L,hC.trans hA,by exact_mod_cast hp,by exact_mod_cast hL',hL,?_⟩
  intro T hT y hy Ω _ P _ N hN
  obtain ⟨E,_,hloc,he,use⟩ := cost T (hs.t₀_ge.trans hT) (-(T:ℝ)) 0 y hy Ω P N hN
  obtain ⟨G,hG,hP,h⟩ := Free.marginal hN hloc he use
  refine ⟨G,hG,hP.trans (mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le),?_⟩
  intro ω hω D s hD hs' l hsize a h₁ h₂ H hH q hq hstart hbest c h₃ h₄ ht
  rw [Real.rpow_natCast] at hsize
  have run := control (-(T:ℝ)) T 0 y (axis (N ω)) hT hy
    (CuttingPlanarity.cutting _) (by simpa only [Int.cast_zero] using h ω hω) D s hD hs' hsize
  have ha : -(T:ℝ) ≤ time a := Prod.Lex.monotone_fst _ _ h₁.2.2.1
  have hb : time (post 0) ≤ -(T:ℝ)+T := by
    change -(↑(0:Time):ℝ) ≤ _
    simp
  have hx : |(q.start:ℝ)-(↑(0:ℤ):ℝ)| ≤ D*S.W T := by simpa using hstart
  have hrange := run a (post 0) h₂.1 h₂.2.1 ha hb (hH.1.trans hH.2)
    q.start hx q rfl (Free.near hq hbest)
  rw [Real.rpow_natCast,mul_right_comm]
  exact Free.prefix_displacement hq hH hrange h₃ h₄ ht

end Supply

end TetrominoDeposition.Sh.Cuts.Parts
