/- Le Chen. The deterministic variational tests hold with arbitrarily
small loss. The radius is chosen before the tolerance and the grid reader. -/
module

public import TetrominoDeposition.Goe.GeoBrownian.Compare
public import TetrominoDeposition.Goe.GeoBrownian.Likely

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace TetrominoDeposition.Goe.Geo.Tilt

variable {T : Type} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ]
  {w : T → Weights} {φ : ℕ → ℕ} {h δ : ℝ}

def Pass (h : ℝ) (w : T → Weights) (rev : Bool) (R ε : ℝ) (m : ℕ) (I : T → Patch R)
    (x : ℝ) (q : T × Sample) :=
  Test rev R ε (scale m) (index (scale m) x) (I q.1) (curve (scale m) q.2)
    (obs w (scale m) (levels h m) rev q (index (scale m) x))

def Near (μ : Measure T) (h : ℝ) (w : T → Weights) (φ : ℕ → ℕ)
    (R : ℝ) (I : ℕ → T → Patch R) :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun m => μ {t | ¬ SliceNear h R ε (φ m) (w t) (I m t)}) atTop (𝓝 0)

set_option maxHeartbeats 750000 in
lemma one (strip : LatticeStrip) (hw : FairWeights μ w)
    (hφ : StrictMono φ) (hd : IsDyadic h) (hh : 0 < h) (hh' : h ≤ 1)
    (p : ℝ) (rev : Bool) (x : ℝ) (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∀ I, Near μ h w φ R I → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∀ᶠ m in atTop, Likely (μ.prod (law p)) δ (Pass h w rev R ε (φ m) (I m) x) := by
  obtain ⟨a,D,C,ha,hD,hC,he⟩ := envelopes strip
  let M := 42 + |p|
  let r := |x|+1
  have hm : 0 ≤ M := by unfold M; positivity
  have hq : 0 < δ/4 := by positivity
  have dec (b : ℝ) : ∀ᶠ u : ℝ in atTop, b * Real.exp (-u) ≤ δ/4 := by
    have t := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul b
    rw [mul_zero] at t
    exact t.eventually (ge_mem_nhds hq)
  obtain ⟨u,hu,hs,hg⟩ := ((eventually_ge_atTop 1).and ((dec 4).and (dec C))).exists
  let bound := Real.sqrt (4 * ((M+D)*u+1+M^2/a+a*r^2 - -(M*(u+r)+D*u+1))/a)
  filter_upwards [eventually_ge_atTop r,eventually_ge_atTop bound] with R hr hb
  intro I hI ε hε e
  have eps := half_pos hε
  have he₁ := often_small hq (A := fun m t => SliceNear h R (ε/2) (φ m) (w t) (I m t))
    (hI _ eps)
  have he₂ := often_small hq (A := fun m t => Errors (scale (φ m)) (levels h (φ m)) rev (w t)
    (index (scale (φ m)) x) (ε/2)) (errors_vanish hw hφ hd hh hh' rev x _ eps)
  filter_upwards [he₁,he₂,inside hφ hd hh R,regular hφ hd hh hh',
    (scale_top hφ).eventually (linear_bound p),
    ((sites x).comp (scale_top hφ)).abs.eventually_lt_const (lt_add_one |x|)] with m h₁ h₂ hR reg lin hx
  let n := scale (φ m)
  let L := levels h (φ m)
  let j := index n x
  have h₃ : Likely μ (δ/4) (fun t => Envelope a D u n L rev (w t) j) :=
    likely_of hq ((he hw reg.1 reg.2.1 reg.2.2 rev j u hu).trans (ENNReal.ofReal_le_ofReal hg))
  have h₄ : Likely (law p) (δ/4) (fun s => Small n s M u) :=
    likely_of hq ((lin u hu).trans (ENNReal.ofReal_le_ofReal hs))
  have E := (((h₁.and h₂).and h₃).pull (measurePreserving_fst (ν := law p)).hasLaw).and
    (h₄.pull (measurePreserving_snd (μ := μ)).hasLaw)
  refine E.enlarge (show δ/4+δ/4+δ/4+δ/4 ≤ δ by linarith) |>.mono ?_
  rintro q ⟨⟨⟨hnear,herr⟩,henv⟩,hwalk⟩
  have hx' : |pos n j| ≤ r := hx.le
  refine test_of (reg.1.trans reg.2.1) reg.2.2 hR hnear herr (hx'.trans hr) ?_
  have small : Errors n L rev (w q.1) j 1 := fun k hk => (herr k hk).trans (by linarith)
  obtain ⟨k,hk,eq,bd⟩ := localized ha hm hwalk henv small hx'
  exact ⟨k,hk,eq,bd.trans hb⟩

end TetrominoDeposition.Goe.Geo.Tilt
