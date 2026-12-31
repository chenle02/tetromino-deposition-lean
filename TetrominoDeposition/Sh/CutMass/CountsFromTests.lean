/- Le Chen. B2–B4. A4 gives the tested count at every dyadic level, D. -/
module

public import TetrominoDeposition.Sh.CutMass.Tests.Grid
public import TetrominoDeposition.Sh.CutMass.Tests.Strips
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

namespace Tests

open Supply

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {S : Scales} {d : Data} {p M d₂ : ℝ} {j : ℕ}

lemma lower_order {X : Ω → ℝ} {q : ℝ} (h : Bound P X q M) (hp : p ≤ q) :
    Bound P X p M := by
  have he := ENNReal.ofReal_le_ofReal hp
  exact ⟨h.1.mono_exponent he, (ENNReal.toReal_mono h.1.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le he)).trans h.2⟩

omit [IsProbabilityMeasure P] in
/-- Read each singleton by the integer-moment hypothesis. This avoids
assuming joint measurability in the continuous centre parameter. -/
lemma one_level {g : ℝ → ℝ} (hs : S.Physical g) (hn : 1 ≤ d.n)
    (ht : S.t₀ ≤ radius j) (hu : radius j ≤ d.n^d₂)
    (A : Finset Index) (ha : ∀ ix ∈ A, Inside d (radius j) (centre S (radius j) ix))
    (H : Ω → Point → Prop) (hm : 0 < M)
    (bound : ∀ F : Finset Point, (∀ z ∈ F, Inside d (radius j) z) →
      Supply.Spaced S (radius j) F → Bound P (fun ω => ((F.filter (H ω)).card : ℝ)) p M) :
    Bound P (fun ω => ((A.filter fun ix => H ω (centre S (radius j) ix)).card : ℝ))
      p (((S.W S.t₀ + 1)*M)*d.n^(2*d₂)) := by
  have hr : 0 < radius j := by unfold radius; positivity
  have hw : 0 < S.W (radius j) := pow_pos (hs.pos _ hr) 2
  let f := centre S (radius j)
  have hF := bound (A.image f) (by
    intro z hz; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz; exact ha i hi)
    (spaced S hr hw A)
  have hsing (i) (hi : i ∈ A) :
      MemLp (fun ω => ((if H ω (f i) then 1 else 0 : ℕ) : ℝ)) (ENNReal.ofReal p) P := by
    have h := bound {f i} (by simpa using ha i hi) (by simp [Supply.Spaced])
    simpa only [Finset.card_filter,Finset.sum_singleton] using h.1
  have hread := (memLp_finsetSum A hsing).aestronglyMeasurable
  refine dominated (scale_bound hF (a := ((2^j * ⌈S.W (radius j)⌉.toNat : ℕ) : ℝ))
    (by positivity) ?_) ?_ (.of_forall fun ω => ?_)
  · exact (mul_le_mul_of_nonneg_right (multiplicity hs ht hn hu) hm.le).trans_eq (by ring)
  · simpa only [Finset.card_filter,Nat.cast_sum,f] using hread
  · rw [Real.norm_of_nonneg (by positivity)]
    exact_mod_cast weighted A S j hw (H ω)

lemma candidate_iff (m : Counts) (v K : ℝ) (ix : Index) :
    Candidate S d m v K (radius j) (centre S (radius j) ix) ↔
      CentreEvent S d m v K j ix := by
  simp only [Candidate,Inside,CentreEvent,and_assoc]

end Tests

open Cover Tests

theorem countsFromTests : CountsFromTests.{u} := by
  intro packed g S hg hs C₀ c₀ h₀ _ C₅ d₁ d₂ K p J h₅ h₁ h₂ h₃ hK hp hJ
  let q := ⌈p⌉₊
  have hpq : p ≤ (q : ℝ) := Nat.le_ceil _
  have hq : 1 ≤ q := by exact_mod_cast hp.trans hpq
  let J' := J+2*C₀
  have hj : 0 < J' := by unfold J'; linarith
  obtain ⟨r₀,M,_,hM,h⟩ := packed g S hg hs K hK q hq
    (Real.exp (exponent d₁ d₂ J')) (Real.exp_pos _)
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp
    ((many h₁ h₂).and ((room h₃).and
      ((tendsto_rpow_atTop h₁).eventually_ge_atTop (max r₀ S.t₀))))
  let B := (S.W S.t₀ + 1)*M
  refine ⟨max (6*C₅*1) B,max 1 n₀,lt_max_of_lt_left (by positivity),le_max_left _ _,?_⟩
  intro Ω _ P _ N hN d hn hd
  obtain ⟨hi,hr,ha⟩ := hn₀ _ (max_le_iff.mp hn).2
  let I := levels d.n d₁ d₂
  obtain ⟨G,hG,hstrip,hbound⟩ := h d Ω P N hN
  have good (j) (hj : j ∈ I) :
      r₀ ≤ radius j ∧ S.t₀ ≤ radius j ∧ radius j ≤ d.n^d₂ ∧
        ∀ ix ∈ band d C₅, Supply.Inside d (radius j) (centre S (radius j) ix) := by
    obtain ⟨hlo,hhi⟩ := radii hd.1 (h₁.trans h₂).le hj
    exact ⟨(max_le_iff.mp ha).1.trans hlo,(max_le_iff.mp ha).2.trans hlo,hhi,
      fun _ hx => interior S hx (by unfold radius; positivity) hhi hr⟩
  refine ⟨G,hG,?_,?_⟩
  · let f := fun ω ix => Frequent I fun j => ω ∈ G j (centre S (radius j) ix)
    have hfail (ix) (hx : ix ∈ band d C₅) :
        P.real {ω | ¬ f ω ix} ≤ 1 * d.n^(-J') := by
      apply few P h₂ hj hd.1 hi.2 (fun j => G j (centre S (radius j) ix))
      intro T hT
      exact hstrip T (fun j => centre S (radius j) ix)
        (fun j hj => ⟨(good j (hT hj)).1,(good j (hT hj)).2.2.2 ix hx⟩) (strips S ix T)
    obtain ⟨E,hE,he,hf⟩ := simultaneous (J := J) P one_pos hd h₅ f hfail
    exact ⟨E,hE,he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (zero_le_one.trans hd.1) _)),hf⟩
  · intro j hj
    obtain ⟨hr₀,ht,hu,hw⟩ := good j hj
    have hb := one_level (P := P) (p := p) hs hd.1 ht hu (band d C₅) hw
      (fun ω z => Supply.Candidate S d (N ω) (g 0) K (radius j) z ∧ ω ∈ G j z)
      hM (fun F hF hsp => by
        have h := lower_order (hbound j hr₀ F hF hsp) hpq
        convert h using 1
        funext ω
        congr 2
        ext z
        simp only [Finset.mem_filter])
    simp only [candidate_iff] at hb
    exact ⟨hb.1,hb.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (zero_le_one.trans hd.1) _))⟩

end TetrominoDeposition.Sh.Cuts.Parts
