/-
Le Chen. I8b. Book, Chapter 20. Adapted from SQ1 Q9, Sh/Spatial/Pair/Cover.lean.
-/
module
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Parts

public import TetrominoDeposition.Sh.UprightSpatial.Moments.Pair.FarMenu
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Pair.Marked
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Gains.SiteRedraw

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Moments.PairBound

open Upright
open Upright.Spatial (sites count)
open Positions
open Graphical
universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → Counts} {t s : Time} {n d : ℕ} {a i : ℤ} {h : ℝ}

open Cell (ClockField fieldOf)
open Cell.Redraw (gate failed TestList)

def loss (J D c om h : ℝ) (j : ℕ) : ℝ≥0∞ :=
  if h ≤ D * 2^j then ENNReal.ofReal (J * Real.exp (-c * ((2:ℝ)^j)^(1-om))) else 0

def Refund (μ : Measure Ω) (N : Ω → Counts) (J D c om δ K c₀ : ℝ) : Prop :=
  ∀ t s : Time, 0 < s → s ≤ t → ∀ (n : ℕ) (a i : ℤ) (h : ℝ), 1 ≤ h →
    ∀ (lev : ℕ → ℕ) (u : ℕ → Time) (z : ℕ → ℤ) (F : ℕ → Set ClockField),
      TestList μ N (fun _ => full) s i om δ K c₀ h lev u z (fun _ => univ) F →
      μ {x | fieldOf (N x) full ∈ failed s (fun _ => univ) F ∧
          Gains.atSite (N x) t s n a h i} ≤
        ∑' j : ℕ, loss J D c om h j *
          μ {x | Gains.atSite (N x) t s n a (D*2^j) i}

lemma refund (hr : Replay.BarRange.{u}) {om δ K c₀ : ℝ}
    (ho : 0 < om) (ho' : om < 1) (hδ : 0 < δ) (hK : 1 ≤ K) (hc : 0 < c₀) :
    ∃ J D c : ℝ, 1 ≤ J ∧ 1 ≤ D ∧ 0 < c ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (N : Ω → Counts), Clocks μ N → Refund μ N J D c om δ K c₀ := by
  obtain ⟨J,D,c,hJ,hD,_,hc,hmain⟩ := Gains.site_redraw hr om ho ho' δ K c₀ hδ hK hc
  refine ⟨J,D,c,hJ,hD,hc,?_⟩
  intro Ω _ P _ N hN t s hs hst n a i h hh l u z F hF
  have h := hmain Ω P N hN t s hs hst n a i h hh l u z F hF univ MeasurableSet.univ
  have eg : gate N (fun _ => full) s univ = univ := by ext; simp [gate]
  rw [eg,univ_inter,Gains.site_prob hN hst] at h
  refine h.trans_eq (tsum_congr fun j => ?_)
  rw [Gains.site_prob hN hst]
  simp only [mem_univ,true_and,loss,ite_mul,zero_mul]

/-- The three charges are the old boundary, the winner after replacement
and the old failed test with the counted site retained. -/
lemma cover (hc : Clocks μ N) (hs : 0 < s) (hst : s ≤ t) (hn : 1 ≤ n)
    {K W : Counts → ℤ} (mW : Measurable W)
    (hK : ∀ x, good x → (∃ k, seam x t s n a k) → seam x t s n a (K x))
    (hW : ∀ x, good x → total x t s n a (W x) = ↑(optimum x t n a))
    {m : ℕ} {R ℓ : Time} {w V b ρ C om δ B c₀ J D c H : ℝ}
    (hR : R = h.toNNReal + (m:Time)*ℓ) (hRs : R ≤ s)
    (hh : 296 ≤ h) (hℓ : h ≤ (ℓ:ℝ)) (hw : w+1 ≤ h)
    (hv : 0 ≤ V) (hb : 0 < b) (hb' : b ≤ 1/2) (hbig : 10^7*h ≤ b*ℓ)
    (ha : h + 3.001*b*ℓ ≤ H) (hd : 2*⌈700*(R:ℝ)⌉₊ + 1 ≤ d)
    (hd' : m*(2*⌈300*(R:ℝ)⌉₊+1) ≤ d)
    (hr : Refund μ N J D c om δ B c₀)
    (ht : IntegerContacts.Screen μ N m s R ℓ i h w V b ρ C om δ B c₀) :
    μ {x | Gains.atSite (N x) t s n a h i} ≤
      prizeAt μ N t s n a H K d i +
      (d:ℝ≥0∞) * (ENNReal.ofReal (Real.exp (1.2*ℓ*ρ)) * prizeAt μ N t s n a H W d i) +
      ∑' j : ℕ, loss J D c om h j * μ {x | Gains.atSite (N x) t s n a (D*2^j) i} := by
  obtain ⟨l,u,z,F,hF,hpass⟩ := ht
  let T := {x | fieldOf (N x) full ∈ failed s (fun _ => univ) F ∧
    Gains.atSite (N x) t s n a h i}
  let U := {x | contact (N x) t s n a H ∧ |i-K (N x)| ≤ (d:ℤ)}
  choose G hG hcG using fun q : Options m R =>
    draw (IntegerContacts.mark_full hc) hs hst mW n a i H d (BarTest.band (centre m R i q) w)
      (show start s ℓ h q.1 ≤ start s ℓ h q.1 + ℓ from le_self_add) (1.2*ℓ*ρ)
  refine le_trans (b := μ ((U ∪ ⋃ q, G q) ∪ T)) (measure_mono_ae ?_) ?_
  · filter_upwards [(depth_and_good hc).2,hpass,ae_all_iff.mpr hG] with x hx hxpass hall hi
    by_cases hf : fieldOf (N x) full ∈ failed s (fun _ => univ) F
    · exact .inr ⟨hf,hi⟩
    left
    obtain ⟨k,hk,hboth⟩ := hi.1
    have hk' := hK _ hx ⟨k,hk⟩
    have e : k = K (N x) :=
      (IntegerContacts.arrivalMonge pathMaxima hx hst (tie_separated hn a)).opposite_unique hk hk'
    by_cases hnear : |i-k| ≤ (d:ℤ)
    · have hhH : h ≤ H := le_trans (le_add_of_nonneg_right (by positivity)) ha
      exact .inl ⟨IntegerContacts.Contact.mono hi.1 hhH, e ▸ hnear⟩
    obtain ⟨_,hwin,hready⟩ := hxpass hf
    obtain ⟨q,hq⟩ := far_menu pathMaxima scoreMaxima hx hst hW hR hRs hh hℓ hw hv hb hb'
      hbig ha hd hwin hready hi (lt_of_not_ge hnear) hk hboth
    exact .inr (mem_iUnion.mpr ⟨q,hall q hq⟩)
  · refine (measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
      (hr t s hs hst n a i h (by linarith) _ _ _ _ hF))
    refine (measure_iUnion_le G).trans ((tsum_le_tsum hcG).trans ?_)
    rw [tsum_fintype,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    have hcard : Fintype.card (Options m R) ≤ d := by simpa [Options] using hd'
    exact mul_le_mul_left (Nat.cast_le.mpr hcard) _

end TetrominoDeposition.Sh.UprightSpatial.Moments.PairBound
