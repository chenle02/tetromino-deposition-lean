/-
Le Chen. Proof of D9 of plan (c), for L:mix-cut-radii: a radius is regular if the path
estimates of L:mix-shell-offers hold for the given field around one origin (s, z), and if
fresh clocks in the cylinder succeed with the required probability. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.CutLinks
public import TetrominoDeposition.Exchange.OptionsWindow
public import TetrominoDeposition.Exchange.OptionsRecentre
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace TetrominoDeposition.Mix

open Cell (AxisZ)
open Exchange
open Shells
open Shells.Count (Rewards whole price)
open Shells.Variables (BoundedPaths Connections nearSite nearTime)

variable {X₀ X : AxisZ} {v r w b T K L δ η N N' R h s : ℝ} {z : ℤ} {l : Ordered.Offers}

/-- The estimates of an offered path in the coordinates of the slab. The bound N' for the duration
and the bound R for the offers are two numbers. -/
theorem offered_controlled (hs : SeenFrom s z X₀ X) (h0 : 0 ≤ s) (hsN : s ≤ N) (hrN : r ≤ N)
    (hh : h ≤ b) (hN : N ≤ N') (hl : ∀ k, |(l.site k:ℝ)-z| ≤ R) (hj : |(l.j:ℝ)-z| ≤ R)
    (hP : OfferedPaths X₀ none v r w b T K L δ η N' R) {j : Bool} {q : History}
    (hq : Contender (whole N X) (price (rewards l) j) h q)
    (hv : ∃ d, q.On none d ∧ |time d - s| ≤ T*r ∧ |(q.site d:ℝ)-z| ≤ K*w) :
    (∀ c, q.On none c → |time c - s| ≤ T*r → |(q.site c:ℝ)-z| ≤ L*w) ∧
    ∀ a c, q.On none a → q.On none c → a ≤ c → |time a - s| ≤ T*r → |time c - s| ≤ T*r →
      |(q.restrict a c).cost v| ≤ L*b ∧
      (time c - time a ≤ δ*r → |(q.site c:ℝ)-q.site a| ≤ η*w) := by
  obtain ⟨_,⟨_,_,_,⟨hw,_⟩,_⟩,_⟩ := id hq
  let l' := if j then l else single l
  have hl' (k) : nearSite R (l'.site k + -z) := by
    change |((l'.site k + -z : ℤ):ℝ)| ≤ R
    push_cast
    unfold l' at k ⊢
    cases j
    · exact hj
    · exact hl k
  have hdur : (carry (-s) (-z) q).duration = N := by
    rw [carry_duration,History.duration,hw.2.1,hw.2.2]
    exact sub_zero N
  have hc := hP l'.size (fun k => l'.site k + -z) l'.offer hl' (carry (-s) (-z) q)
    (by rwa [hdur]) (by rwa [hdur])
    (by change time q.first + -s ≤ 0; rw [hw.2.1]; change (0:ℝ) + -s ≤ 0; linarith)
    (by change 0 ≤ time q.last + -s; rw [hw.2.2]; change 0 ≤ N + -s; linarith)
    (carry_competes hs hh hq) (by
      obtain ⟨d,hd,hd1,hd2⟩ := hv
      exact ⟨_,carry_on hd,carry_near.mpr hd1,carry_near_site.mpr hd2⟩)
  refine ⟨fun c hc' ht => carry_near_site.mp (hc.1 _ (carry_on hc') (carry_near.mpr ht)),
    fun a c ha hc' hac ta tc => ?_⟩
  obtain ⟨k1,k2⟩ := hc.2 _ _ (carry_on ha) (carry_on hc') (moveLayer_le.mpr hac)
    (carry_near.mpr ta) (carry_near.mpr tc)
  constructor
  · rw [carry_restrict] at k1
    unfold History.cost at k1 ⊢
    rwa [carry_reward,carry_duration] at k1
  · intro hd
    have k := k2 (by change time c + -s - (time a + -s) ≤ δ*r; linarith)
    rw [carry_site,carry_site] at k
    push_cast at k
    rwa [add_sub_add_right_eq_sub] at k

/-- **A regular radius from the path estimates.** The estimates for offered paths are used with the
site radius K, and those for connections with K'. -/
theorem regular_of_paths {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → AxisZ}
    {T' A gap K' L₁ L₂ δ₁ η₁ δ₂ η₂ D₀ B B' t u e : ℝ} {y : ℤ} {p : Bool → History}
    (hs : SeenFrom s z X₀ X) (hr : 0 < r) (hw : 1 ≤ w) (hb : 0 ≤ b) (hD₀ : 1 ≤ D₀)
    (hst : |t - s| ≤ r) (hut : |u - s| ≤ r) (hyz : |(y:ℝ)-z| ≤ w)
    (h0 : 0 ≤ s) (hsN : s ≤ N) (ht0 : 0 ≤ t) (htN : t ≤ N) (hrN : r ≤ N) (hN : N ≤ N')
    (hlow : 15*r ≤ u) (hhigh : u + 9*r ≤ N)
    (hl : ∀ k, |(l.site k:ℝ)-z| ≤ R) (hj : |(l.j:ℝ)-z| ≤ R) (he : e ≤ b)
    (hP : OfferedPaths X₀ none v r w b T K L δ η N' R) (hT : 56 ≤ T) (hK : D₀ ≤ K) (hL : L ≤ B)
    (hBP : BoundedPaths X₀ none v r w b T' K' A L₁ δ₁ η₁)
    (hC : Connections X₀ none v r w b T' K' gap L₂ δ₂ η₂) (hT' : 16 ≤ T') (hgap : gap ≤ 3)
    (hA : L₂ ≤ A) (hK₁ : cylinderRadius D₀ B + 2 ≤ K') (hK₂ : B ≤ K') (hL₁ : L₁ + 1 ≤ B')
    (hL₂ : L₂ + 1 ≤ B') (hp : CutPair N t e z X (rewards l) p)
    (hfresh : P.real {ω | ¬ Refilled v r w b (cylinderRadius D₀ B) B' u y p
      (fillBox (u-6*r) (u+6*r) (cylinderSites w (cylinderRadius D₀ B) y) X (F ω))} ≤ 1/10) :
    RegularRadius P F v N r w b D₀ B B' η δ t u z y X (rewards l) p := by
  have hw0 : 0 ≤ w := by linarith
  obtain ⟨s1,s2⟩ := abs_le.mp hst
  obtain ⟨u1,u2⟩ := abs_le.mp hut
  have hTr : 56*r ≤ T*r := mul_le_mul_of_nonneg_right hT hr.le
  have hKw : D₀*w ≤ K*w := mul_le_mul_of_nonneg_right hK hw0
  have hLw : L*w ≤ B*w := mul_le_mul_of_nonneg_right hL hw0
  have hLb : L*b ≤ B*b := mul_le_mul_of_nonneg_right hL hb
  have mv {c : Layer} {m : ℝ} (hm : m ≤ 55) (hc : |time c - t| ≤ m*r) : |time c - s| ≤ T*r := by
    have := mul_le_mul_of_nonneg_right hm hr.le
    have := abs_sub_le (time c) t s
    linarith
  have hon {q : History} (hq : whole N X q) : q.On none (before t) :=
    ⟨.inl rfl,hq.2.1.trans_le (Selected.before_mono ht0),
      ((Diameter.splice_before_lt_after t).le.trans (Selected.after_mono htN)).trans_eq
        hq.2.2.symm⟩
  have hts : |time (before t) - s| ≤ T*r := hst.trans (by linarith)
  have path {j : Bool} {k : ℝ} {q : History}
      (hq : Contender (whole N X) (price (rewards l) j) k q) : whole N X q := by
    obtain ⟨_,⟨_,_,_,⟨hw,_⟩,_⟩,_⟩ := hq
    exact hw
  have key (j : Bool) := offered_controlled hs h0 hsN hrN he hN hl hj hP (hp.slack j)
    ⟨_,hon (path (hp.slack j)),hts,(hp.near j _ (hon (path (hp.slack j))) rfl).trans
      ((by nlinarith : (1:ℝ) ≤ D₀*w).trans hKw)⟩
  have hsite (j : Bool) (c : Layer) (hc : (p j).On none c) (ht : |time c - t| ≤ 55*r) :
      |((p j).site c:ℝ)-z| ≤ B*w := ((key j).1 c hc (mv le_rfl ht)).trans hLw
  have on (j : Bool) (c : Layer) (hc : IsLayer none c) (h1 : 0 ≤ time c) (h2 : time c ≤ N)
      (hc' : before (time c) ≤ c) (hc'' : c ≤ after (time c)) : (p j).On none c :=
    ⟨hc,(path (hp.slack j)).2.1.trans_le ((Selected.before_mono h1).trans hc'),
      (hc''.trans (Selected.after_mono h2)).trans_eq (path (hp.slack j)).2.2.symm⟩
  refine ⟨hsite,fun j a c ha hc hac ta tc => (((key j).2 a c ha hc hac (mv le_rfl ta)
    (mv le_rfl tc)).1).trans hLb,fun j q hq hin a c ha hc ta tc hac => ?_,
    (refilled_of_paths hs hBP hC hT' hgap hA hr hw hb hK₁ hK₂ hL₁ hL₂ hut hyz fun j => ⟨?_,?_⟩).1,
    hfresh⟩
  · have hv := (offered_controlled hs h0 hsN hrN le_rfl hN hl hj hP hq
      ⟨_,hon (path hq),hts,(hin _ (hon (path hq))
        (by change |t-t| ≤ _; rw [sub_self,abs_zero]; positivity)).trans hKw⟩).2
    rcases le_total a c with k | k
    · rw [abs_sub_comm]
      exact (hv a c ha hc k (mv (by norm_num) ta) (mv (by norm_num) tc)).2
        ((le_abs_self _).trans ((abs_sub_comm _ _).trans_le hac))
    · exact (hv c a hc ha k (mv (by norm_num) tc) (mv (by norm_num) ta)).2
        ((le_abs_self _).trans hac)
  · refine hsite j _ (on j _ (.inl rfl) ?_ ?_ le_rfl (Diameter.splice_before_lt_after _).le) ?_
    · change 0 ≤ u-15*r; linarith
    · change u-15*r ≤ N; linarith
    · change |u-15*r-t| ≤ 55*r; exact abs_le.mpr ⟨by linarith,by linarith⟩
  · refine hsite j _ (on j _ (.inr (.inl rfl)) ?_ ?_ (Diameter.splice_before_lt_after _).le
      le_rfl) ?_
    · change 0 ≤ u+9*r; linarith
    · change u+9*r ≤ N; linarith
    · change |u+9*r-t| ≤ 55*r; exact abs_le.mpr ⟨by linarith,by linarith⟩

end TetrominoDeposition.Mix
