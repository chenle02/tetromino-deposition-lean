/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. A strip rounded
by quantiles preserves the mean bar cost. Adapted from Shells.Interior, PackStrip, PackJoin,
PackRound.
-/
module

public import TetrominoDeposition.Sh.UprightBandsProofPrices

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior.BarBand

open Cell (AxisZ)
open Pack
open Diameter (splice_start splice_two)

variable {ι : Type} [Fintype ι] {X : AxisZ} {J : Set ℤ} {p : ι → History} {a b c : Layer}
  {m : ι → ℝ} {v : ℝ}

/-- The integral preserves cost. At each level of cumulative mass the chosen
path occupies the corresponding quantile at every layer of the strip. -/
def Rounding (X : AxisZ) (J : Set ℤ) (m : ι → ℝ) (p : ι → History) (v : ℝ) (a b : Layer) : Prop :=
  ∃ F : ℝ → ℝ, Integrable F ∧
    (∫ t in (0:ℝ)..(∑ i, m i), F t) = (∑ i, m i * ((p i).restrict a b).bandCost v) ∧
    ∀ t ∈ Ioc 0 (∑ i, m i), ∃ q : History,
      q.Across X none a b ∧ q.Confined none J ∧ F t = q.bandCost v ∧
      ∀ c ∈ Icc a b, Rank m (fun i => (p i).site c) t (q.site c)

lemma single (hs : Strip X J p a b) (hx : RegularAxis X) (hc : Cutting X)
    (hm : ∀ i, 0 ≤ m i) (v : ℝ) (ho : OnePost (piece p a b)) : Rounding X J m p v a b := by
  have hcut (i) := hc.1 (p i) none (hs.valid i) a b hs.first hs.last (hs.span i)
  obtain ⟨F,hf,he,hr⟩ := lottery hm (key_injective (piece p a b))
    (fun i => (piece p a b i).bandCost v)
  refine ⟨F,hf,he,fun t ht => ?_⟩
  obtain ⟨i,hi,hit⟩ := hr t ht
  refine ⟨piece p a b i,(hcut i).1,
    cyl_restrict hc (hs.valid i) (hs.confined i) hs.first hs.last (hs.span i),hit,?_⟩
  intro c hh
  have heq : (fun j => (p j).site c) = fun j => (piece p a b j).site c :=
    funext fun j => ((hcut j).2 c hh).symm
  rw [heq]
  exact Rank.push hm hi (ho.key_site hx (fun j => (hcut j).1.1) c)

lemma glue (hs : Strip X J p a b) (hc : Cutting X) (hm : ∀ i, 0 ≤ m i)
    (hl : IsLayer none c) (hac : a ≤ c) (hcb : c ≤ b)
    (h₁ : Rounding X J m p v a c) (h₂ : Rounding X J m p v c b) : Rounding X J m p v a b := by
  obtain ⟨F,hf,he,hleft⟩ := h₁
  obtain ⟨G,hg,hh,hright⟩ := h₂
  refine ⟨fun t => F t + G t,hf.add hg,?_,?_⟩
  · rw [intervalIntegral.integral_add hf.intervalIntegrable hg.intervalIntegrable,
      he,hh,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_add,splice_cost_split hc (hs.valid i) hs.first hl hs.last (hs.span i) hac hcb v]
  intro t ht
  obtain ⟨q,hq,hqJ,hfq,hqr⟩ := hleft t ht
  obtain ⟨r,hr,hrJ,hgr,hrr⟩ := hright t ht
  have hs : q.finish = r.start := by
    rw [History.finish,hq.2.2,splice_start hc hr.1,hr.2.1]
    exact Rank.unique hm (hqr c ⟨hac,le_rfl⟩) (hrr c ⟨le_rfl,hcb⟩)
  refine ⟨q.join r,(splice_two hc hq hr hs).1,cyl_join hc hq hr hs hqJ hrJ,?_,?_⟩
  · simp only [hfq,hgr,join_cost (hq.2.2.trans hr.2.1.symm)]
  obtain ⟨hl,hr'⟩ := Selected.joined_sites hc hq hr hs
  intro d hd
  rcases le_total d c with h | h
  · rw [hl d ⟨hd.1,h⟩]
    exact hqr d ⟨hd.1,h⟩
  · rw [hr' d ⟨h,hd.2⟩]
    exact hrr d ⟨h,hd.2⟩

lemma round_aux (hx : RegularAxis X) (hc : Cutting X)
    (hm : ∀ i, 0 ≤ m i) (v : ℝ) (T : Finset Layer) (hs : Strip X J p a b)
    (hT : ∀ c ∈ Ioc a b, Active p c → c ∈ T) : Rounding X J m p v a b := by
  induction T using Finset.strongInductionOn generalizing a b with | _ T ih
  rcases posts_or_single p a b with ⟨u,hu,w,hw,hu',hw',huw⟩ | ho
  · have hl := hs.layer hu'
    obtain ⟨h₁,h₂⟩ := hs.split hu hl
    refine glue hs hc hm hl hu.1.le hu.2 ?_ ?_
    · refine ih _ (Finset.erase_ssubset (hT w hw hw')) h₁ ?_
      exact fun c hh ha => Finset.mem_erase.mpr
        ⟨(hh.2.trans_lt huw).ne,hT c ⟨hh.1,hh.2.trans hu.2⟩ ha⟩
    · refine ih _ (Finset.erase_ssubset (hT u hu hu')) h₂ ?_
      exact fun c hh ha => Finset.mem_erase.mpr
        ⟨hh.1.ne',hT c ⟨hu.1.trans hh.1,hh.2⟩ ha⟩
  · exact single hs hx hc hm v ho

lemma round (hs : Strip X J p a b) (hx : RegularAxis X) (hc : Cutting X)
    (hm : ∀ i, 0 ≤ m i) (v : ℝ) : Rounding X J m p v a b := by
  let T := Finset.univ.biUnion fun i => ((p i).steps.map Decision.post).toFinset
  apply round_aux hx hc hm v T hs
  rintro c _ ⟨i,d,hd,rfl⟩
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨d,hd,rfl⟩)⟩

end TetrominoDeposition.Shells.Interior.BarBand
