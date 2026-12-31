/-
Le Chen. Proof of D9 of plan (c): L:mix-cut-radii from the shells (C8) and good radii (C9).
Outside two events, one for the old field and one for the refilled fields, at every rounded
cut all but a fraction ε of the radii have a good old field and refilled fields that are good
with probability at least 9/10. Such a radius is regular. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.CutRadiiTarget
public import TetrominoDeposition.Mix.CutOrigins
import TetrominoDeposition.Mix.CutFields
import TetrominoDeposition.Mix.CutSizes
import TetrominoDeposition.Exchange.CutsOrigin
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set MeasureTheory

universe v

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Cell (AxisZ)
open Exchange
open Shells
open Shells.Variables (radius indices)

/-- A union of two sets of radii, for any way to decide the three properties. -/
lemma few_union {R : Finset ℕ} {ε : ℝ} {P P₁ P₂ : ℕ → Prop} [DecidablePred P] [DecidablePred P₁]
    [DecidablePred P₂] (h : ∀ j ∈ R, ¬ P₁ j → ¬ P₂ j → ¬ P j)
    (h1 : ((R.filter P₁).card : ℝ) ≤ ε/2 * R.card) (h2 : ((R.filter P₂).card : ℝ) ≤ ε/2 * R.card) :
    ((R.filter P).card : ℝ) ≤ ε * R.card := by
  have hs : R.filter P ⊆ R.filter P₁ ∪ R.filter P₂ := fun j hj => by
    obtain ⟨hj,hP⟩ := Finset.mem_filter.mp hj
    by_contra hn
    rw [Finset.mem_union,not_or] at hn
    exact h j hj (fun k => hn.1 (Finset.mem_filter.mpr ⟨hj,k⟩))
      (fun k => hn.2 (Finset.mem_filter.mpr ⟨hj,k⟩)) hP
  have hc : ((R.filter P).card : ℝ) ≤ (R.filter P₁).card + (R.filter P₂).card := by
    exact_mod_cast (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  linarith

open scoped Classical in
/-- The same count for a property U and a probability m. -/
lemma few_of_not_bad {R : Finset ℕ} {ε : ℝ} {U G : ℕ → Prop} {m : ℕ → ℝ}
    (h : ¬ (ε/2 * (R.card:ℝ) < ((R.filter fun j => ¬ U j).card:ℝ) ∨
      ε/2 * (R.card:ℝ) < ((R.filter fun j => 1/10 < m j).card:ℝ)))
    (hG : ∀ j ∈ R, U j → m j ≤ 1/10 → G j) :
    ((R.filter fun j => ¬ G j).card : ℝ) ≤ ε * R.card := by
  obtain ⟨b1,b2⟩ := not_or.mp h
  exact few_union (fun j hj h1 h2 => not_not.mpr (hG j hj (not_not.mp h1) (not_lt.mp h2)))
    (not_lt.mp b1) (not_lt.mp b2)

section OneDiagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The box of the radius 2^j at the rounded cut i, with the scale A. -/
def boxTime (j : ℕ) (i : ℝ × ℤ) : ℝ := meshTime X (radius j) i

def boxSites (A : ℝ → ℝ) (D : ℝ) (j : ℕ) (i : ℝ × ℤ) : Set ℤ :=
  cylinderSites (A (radius j) ^ 2) D (meshSite (A (radius j) ^ 2) i)

open scoped Classical in
/-- The old field ψ ω, seen from the rounded cut i, fails Q at more than a fraction η of the radii,
or its refilled fields do so with probability above 1/10. -/
def BadOrigin (A : ℝ → ℝ) (D η : ℝ) (R : Finset ℕ) (Q : ℕ → AxisZ → Prop) (ψ : S × S → AxisZ)
    (i : ℝ × ℤ) (ω : S × S) : Prop :=
  η * (R.card : ℝ) < ((R.filter fun j => ¬ ∃ Y₀, SeenFrom i.1 i.2 Y₀ (ψ ω) ∧ Q j Y₀).card : ℝ) ∨
  η * (R.card : ℝ) < ((R.filter fun j =>
    1/10 < (X.law.prod X.law).real {ω' | ¬ ∃ Y₀, SeenFrom i.1 i.2 Y₀
      (fillBox (boxTime X j i - 6*(radius j/X.α)) (boxTime X j i + 6*(radius j/X.α))
        (boxSites A D j i) (ψ ω) (film X ω')) ∧ Q j Y₀}).card : ℝ)

open scoped Classical in
/-- The two events together, at all origins. -/
theorem bad_origins (A : ℝ → ℝ) (D : ℝ) {η b N : ℝ} (R : Finset ℕ) (Q : ℕ → AxisZ → Prop)
    (O : Finset (ℝ × ℤ)) {ψ : S × S → AxisZ}
    (hψ : ∀ᵐ w ∂X.law.prod X.law, SeenFrom (-N) 0 (ψ w) (film X w))
    (hψr : ∀ᵐ w ∂X.law.prod X.law, RegularAxis (ψ w))
    (h : ∀ φ χ : S × S → AxisZ, FilmCopy X φ → FilmCopy X χ → ∀ (lo hi : ℕ → ℝ) (F : ℕ → Set ℤ),
      (X.law.prod X.law).real {ω | η * (R.card : ℝ) < ((R.filter fun j =>
        1/10 < (X.law.prod X.law).real {ω' | ¬ Q j
          (fillBox (lo j) (hi j) (F j) (φ ω) (χ ω'))}).card : ℝ)} ≤ b) :
    (X.law.prod X.law).real {ω | ∃ i ∈ O, BadOrigin X A D η R Q ψ i ω} ≤ 2 * (O.card * b) := by
  have h1 := all_origins X Q R O hψ hψr (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => ∅)
    (fun _ _ => le_rfl) h
  have h2 := all_origins X Q R O hψ hψr
    (fun i j => boxTime X j i - 6*(radius j/X.α)) (fun i j => boxTime X j i + 6*(radius j/X.α))
    (fun i j => boxSites A D j i) (fun i j => by
      have := div_pos (Shells.Variables.radius_pos j) X.pos
      linarith) h
  rw [two_mul]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add h1 h2))
  rintro ω ⟨i,hi,hb | hb⟩
  · refine .inl ⟨i,hi,lt_of_lt_of_le hb (Nat.cast_le.mpr (Finset.card_le_card fun j hj => ?_))⟩
    obtain ⟨hj,hQ⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨hj,?_⟩
    simp only [fillBox_empty,hQ,not_false_eq_true]
    rw [show {_ω' : S × S | True} = univ from rfl,probReal_univ]
    norm_num
  · exact .inr ⟨i,hi,hb⟩

open scoped Classical in
/-- At an origin that is not bad, a property G of the radii follows from the two estimates at all
but a fraction ε of them. -/
lemma few_radii {A : ℝ → ℝ} {D ε : ℝ} {R : Finset ℕ} {Q : ℕ → AxisZ → Prop} {ψ : S × S → AxisZ}
    {o : Cut} {ω : S × S} (h : ¬ BadOrigin X A D (ε/2) R Q ψ (cutOrigin X o) ω) {G : ℕ → Prop}
    (hG : ∀ j ∈ R, (∃ Y₀, SeenFrom (cutOrigin X o).1 o.2 Y₀ (ψ ω) ∧ Q j Y₀) →
      (X.law.prod X.law).real {ω' | ¬ ∃ Y₀, SeenFrom (cutOrigin X o).1 o.2 Y₀
        (fillBox (meshTime X (radius j) o - 6*(radius j/X.α))
          (meshTime X (radius j) o + 6*(radius j/X.α))
          (cylinderSites (A (radius j)^2) D (meshSite (A (radius j)^2) o)) (ψ ω) (film X ω')) ∧
            Q j Y₀} ≤ 1/10 → G j) :
    ((R.filter fun j => ¬ G j).card : ℝ) ≤ ε * R.card := by
  refine few_of_not_bad h fun j hj h1 h2 => hG j hj h1 ?_
  rw [← meshTime_origin]
  exact h2

/-- **One radius at one cut.** The old field X₁ is good, seen from the rounded cut, and its refilled
fields are good with probability at least 9/10. Then the radius is regular in every field Y that
agrees with X₁ up to the horizon N. -/
theorem regular_at_cut {N N' M r a e D₀ B B' K' L₁ L₂ η δ δ₁ δ₂ : ℝ} {o : Cut} {l : Ordered.Offers}
    {X₁ Y : AxisZ} {G : AxisZ → Prop} {p : Bool → History}
    (hest : ∀ Y₀, G Y₀ →
      OfferedPaths Y₀ none (rawSpeed X) (r/X.α) (a^2) (a/X.d) 56 D₀ B δ η N' M ∧
      Shells.Variables.BoundedPaths Y₀ none (rawSpeed X) (r/X.α) (a^2) (a/X.d) 56 K' L₂ L₁ δ₁ 1 ∧
      Shells.Variables.Connections Y₀ none (rawSpeed X) (r/X.α) (a^2) (a/X.d) 56 K' 3 L₂ δ₂ 1)
    (hold : ∃ Y₀, SeenFrom (cutOrigin X o).1 o.2 Y₀ X₁ ∧ G Y₀)
    (hnew : (X.law.prod X.law).real {ω | ¬ ∃ Y₀, SeenFrom (cutOrigin X o).1 o.2 Y₀
      (fillBox (meshTime X r o - 6*(r/X.α)) (meshTime X r o + 6*(r/X.α))
        (cylinderSites (a^2) (cylinderRadius D₀ B) (meshSite (a^2) o)) X₁ (film X ω)) ∧
          G Y₀} ≤ 1/10)
    (hD₀ : 1 ≤ D₀) (hK₁ : cylinderRadius D₀ B + 2 ≤ K') (hK₂ : B ≤ K') (hL₁ : L₁ + 1 ≤ B')
    (hL₂ : L₂ + 1 ≤ B') (hr1 : 1 ≤ r) (ha1 : 1 ≤ a) (hroom : 22*r ≤ X.α * o.1) (ho : o.1 ≤ N/2)
    (hN : N ≤ N') (hl : ∀ k, |(l.site k:ℝ)-o.2| ≤ M) (hj : |(l.j:ℝ)-o.2| ≤ M) (he : e ≤ a/X.d)
    (hX₁ : RegularAxis X₁) (hY : RegularAxis Y) (hY' : SameUpTo N X₁ Y)
    (hp : CutPair N o.1 e o.2 Y (rewards l) p) :
    RegularRadius (X.law.prod X.law) (film X) (rawSpeed X) N (r/X.α) (a^2) (a/X.d) D₀ B B' η δ
      o.1 (meshTime X r o) o.2 (meshSite (a^2) o) Y (rewards l) p := by
  have ha := X.pos
  have hr0 : 0 < r := by linarith
  have hr : 0 < r / X.α := div_pos hr0 ha
  have hw1 : 1 ≤ a^2 := one_le_pow₀ ha1
  have hb0 : 0 ≤ a / X.d := div_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hroom' : 22 * (r / X.α) ≤ o.1 := by
    rw [mul_div_assoc',div_le_iff₀ ha]
    linarith
  have hunit : 1 / (X.α:ℝ) ≤ r / X.α := div_le_div_of_nonneg_right hr1 ha.le
  obtain ⟨n1,n2⟩ := cutOrigin_near X o
  have n3 := meshTime_near X hr0 o
  obtain ⟨n4,n5⟩ := abs_le.mp n3
  have hhigh : meshTime X r o + 9*(r/X.α) ≤ N := by linarith
  have hreg := regular_of_fields (F := film X) (G := G) (l := l) hest hold hnew hr hw1 hb0 hD₀
    (abs_le.mpr ⟨by linarith,by linarith⟩) n3 (meshSite_near hw1 o)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hN (by linarith) hhigh
    hl hj he le_rfl le_rfl le_rfl (by norm_num) le_rfl le_rfl hK₁ hK₂ hL₁ hL₂
    (cutPair_same hY'.symm hp)
  exact regular_same hY' hr hhigh (safe_fixed X hX₁ (film_axis_regular X) (film_still X))
    (safe_fixed X hY (film_axis_regular X) (film_still X)) hreg

/-- All sites of the lists are within n⁶ of the site of a cut. -/
lemma lists_near_cut {n W g : ℝ} {z : ℤ} {l : Ordered.Offers} (hn : 3 ≤ n) (hg : g ≤ 1)
    (hW : W ≤ n) (hW0 : 0 ≤ W) (h : CutLists 4 (1/4) n W g l) (hz : |(z:ℝ)| ≤ n^4) :
    (∀ k, |(l.site k:ℝ)-z| ≤ n^(6:ℝ)) ∧ |(l.j:ℝ)-z| ≤ n^(6:ℝ) := by
  obtain ⟨m1,m2⟩ := lists_near (by linarith) hg hW h hW0
  have h6 : 4*n^2 + n^4 ≤ n^(6:ℝ) := by
    rw [show n^(6:ℝ) = n^6 by norm_cast]
    have h9 : 9 ≤ n^2 := by nlinarith
    have h4 : 9 * n^2 ≤ n^4 := by nlinarith [sq_nonneg n]
    have h5 : 9 * n^4 ≤ n^6 := by nlinarith [sq_nonneg (n^2)]
    linarith [sq_nonneg (n^2)]
  exact ⟨fun k => (abs_sub _ _).trans (by linarith [m1 k]),(abs_sub _ _).trans (by linarith)⟩

/-- **One diagram.** The estimates of the good fields Q at all radii, and the bound β for the number
of radii where they fail, give the bound for all cuts of 𝓑. -/
theorem most_regular {A A₀ : ℝ → ℝ} {hor : ℕ → ℝ} {n : ℕ} {l : Ordered.Offers}
    {ρ D₀ ε B B' η δ δ₁ δ₂ K' L₁ L₂ N' M β : ℝ} (Q : ℕ → AxisZ → Prop) (hN0 : 0 ≤ hor n)
    (hcount : ∀ φ χ : S × S → AxisZ, FilmCopy X φ → FilmCopy X χ →
      ∀ (lo hi : ℕ → ℝ) (F : ℕ → Set ℤ), let R := indices (1-ρ/2) (1-ρ/4) n
      (X.law.prod X.law).real {ω | ε/2 * (R.card : ℝ) < ((R.filter fun j =>
        1/10 < (X.law.prod X.law).real {ω' | ¬ Q j
          (fillBox (lo j) (hi j) (F j) (φ ω) (χ ω'))}).card : ℝ)} ≤ β)
    (hest : ∀ j ∈ indices (1-ρ/2) (1-ρ/4) n, ∀ Y₀, Q j Y₀ →
      OfferedPaths Y₀ none (rawSpeed X) (radius j/X.α) (A₀ (radius j)^2) (A₀ (radius j)/X.d) 56 D₀ B
        δ η N' M ∧
      Shells.Variables.BoundedPaths Y₀ none (rawSpeed X) (radius j/X.α) (A₀ (radius j)^2)
        (A₀ (radius j)/X.d) 56 K' L₂ L₁ δ₁ 1 ∧
      Shells.Variables.Connections Y₀ none (rawSpeed X) (radius j/X.α) (A₀ (radius j)^2)
        (A₀ (radius j)/X.d) 56 K' 3 L₂ δ₂ 1)
    (hsize : ∀ j ∈ indices (1-ρ/2) (1-ρ/4) n, A (radius j) = A₀ (radius j) ∧ 1 ≤ A₀ (radius j) ∧
      22 * radius j ≤ (n:ℝ)^(1-ρ/8) ∧ cutSlack X n ≤ A₀ (radius j) / X.d)
    (hD₀ : 1 ≤ D₀) (hK₁ : cylinderRadius D₀ B + 2 ≤ K') (hK₂ : B ≤ K') (hL₁ : L₁ + 1 ≤ B')
    (hL₂ : L₂ + 1 ≤ B') (hN : hor n ≤ N')
    (hcuts : ∀ o ∈ stickyBulk X hor n ρ, cutOrigin X o ∈ cutOrigins X n ∧
      (∀ k, |(l.site k:ℝ)-o.2| ≤ M) ∧ |(l.j:ℝ)-o.2| ≤ M) :
    X.law.real {ω | ¬ MostRegular X hor A n l ρ D₀ ε B B' η δ ω} ≤
      2 * ((cutOrigins X n).card * β) := by
  classical
  obtain ⟨ψ,-,hψ,hψs⟩ := seen_film X (-(hor n)) 0
  have hψr : ∀ᵐ w ∂X.law.prod X.law, RegularAxis (ψ w) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hψs] with w hw
    obtain ⟨_,h⟩ := hw.exists
    exact h.left
  refine le_trans ?_ (bad_origins X A₀ (cylinderRadius D₀ B) _ Q (cutOrigins X n) hψ hψr hcount)
  set bad := {ω : S | ¬ MostRegular X hor A n l ρ D₀ ε B B' η δ ω}
  have e : X.law.real bad = (X.law.prod X.law).real (univ ×ˢ bad) := by
    rw [measureReal_def,measureReal_def,Measure.prod_prod,measure_univ,one_mul]
  rw [e]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hψ,hψr] with w hw hwr hin
  by_contra hnb
  refine hin.2 fun Y hY hsh o ho p hp => ?_
  obtain ⟨hi,hl,hj⟩ := hcuts o ho
  refine few_radii X (fun h => hnb ⟨_,hi,h⟩) fun j hjR hold hfresh => ?_
  obtain ⟨s1,s2,s3,s4⟩ := hsize j hjR
  have key := regular_at_cut X (hest j hjR) hold hfresh hD₀ hK₁ hK₂ hL₁ hL₂
    (one_le_pow₀ one_le_two) s2 (s3.trans ho.1) ho.2.1 hN hl hj s4 hwr hY
    (same_of_shifted X hN0 hw hsh) hp
  unfold RegularAt
  rw [s1]
  exact key

end OneDiagram

/-- The total of the two events. -/
lemma total_small {ε J n c : ℝ} (hε : 0 < ε) (hn : 1 ≤ n) (hH : 480/ε ≤ n) (hc : c ≤ 6*n^6) :
    2 * (c * (2/(1/10*(ε/2)) * n ^ (-(J+7)))) ≤ n ^ (-J) := by
  have h0 : 0 < n := by linarith
  have hp : 0 ≤ n ^ (-(J+7)) := Real.rpow_nonneg h0.le _
  have e : n ^ (-J) = n * (n^6 * n ^ (-(J+7))) := by
    rw [← mul_assoc,← pow_succ',← Real.rpow_natCast,← Real.rpow_add h0]
    congr 1
    push_cast
    ring
  rw [e]
  calc 2 * (c * (2/(1/10*(ε/2)) * n ^ (-(J+7))))
      ≤ 2 * (6*n^6 * (2/(1/10*(ε/2)) * n ^ (-(J+7)))) := by gcongr
    _ = 480/ε * (n^6 * n ^ (-(J+7))) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hH (by positivity)

/-- **L:mix-cut-radii** from the shells and good radii. -/
theorem cutRadiiSupply : CutRadiiSupply.{v} := by
  classical
  intro hscale hshell hcount hgood a b R₀ t₀ hratio ρ ζ D₀ ε J hρ hρ' hζ hζρ hD₀ hε hε1 hJ
  obtain ⟨c,q,s₀,hc,hq,hs₀,hsc⟩ := hscale
  obtain ⟨ε₀,t₁,e1,e2,ht₁,hpath⟩ := path_constants hgood
  obtain ⟨tₛ,G,g1,g2,hfill⟩ := refilled_good hshell hcount
  obtain ⟨k,r₀,k1,k2,hfill⟩ := hfill ε₀ e1 e2
  obtain ⟨C,c1,hfill⟩ := hfill (max r₀ t₁) (le_max_left _ _)
  set rs := max r₀ t₁
  have hξ : 0 < 1 - ρ/2 := by linarith
  obtain ⟨κ,hκ,hpath⟩ := hpath tₛ rs C G k g1 (k2.trans (le_max_left _ _)) (le_max_right _ _) c1
    g2 k1 (1-ρ/2) 6 hξ (by linarith)
  obtain ⟨Z,m₀,hZ,-,hfill⟩ := hfill κ (1-ρ/2) (1-ρ/4) (1/10) (ε/2) (J+7) hκ hξ (by linarith)
    (by norm_num) (by norm_num) (half_pos hε) (by linarith) (by linarith)
  obtain ⟨B,B',K',L₁,L₂,hB,hB',hK₁,hK₂,hL₁,hL₂,hpath⟩ := hpath Z D₀ hZ hD₀
  refine ⟨B,B',hB,hB',fun η hη => ?_⟩
  obtain ⟨δ,δ₁,δ₂,m₁,hδ,hpath⟩ := hpath η hη
  obtain ⟨n₀,hn₀⟩ := large_size hρ hρ' hq hc (max t₀ (max tₛ s₀)) (max (480/ε) (max m₀ m₁))
  refine ⟨δ,max n₀ 1,hδ,le_max_right _ _,fun S _ X A hA hor n hn hhor g hg l hl => ?_⟩
  have hsize := hn₀ n ((le_max_left _ _).trans hn)
  have ha := X.pos
  have hd : 0 ≤ X.d := Real.sqrt_nonneg _
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by have := hsize.three; omega : 1 ≤ n)
  have hn3 : (3:ℝ) ≤ n := by exact_mod_cast hsize.three
  have hn0 : (0:ℝ) < n := by linarith
  have pw {x y : ℝ} (h : x ≤ y) : (n:ℝ)^x ≤ (n:ℝ)^y := Real.rpow_le_rpow_of_exponent_le hn1 h
  have ne : (n:ℝ)^(1-ρ/2) ≤ n := (pw (by linarith)).trans_eq (Real.rpow_one _)
  obtain ⟨⟨A₀,hA₀⟩,hfill⟩ := hfill S X
  obtain ⟨⟨lam,hlam⟩,hfill⟩ := hfill A₀ hA₀
  have hages {s : ℝ} (h : (n:ℝ)^(1-ρ/2) ≤ s) : t₀ ≤ s ∧ tₛ ≤ s ∧ s₀ ≤ s :=
    ⟨((le_max_left _ _).trans hsize.ages).trans h,
      (((le_max_left _ _).trans (le_max_right _ _)).trans hsize.ages).trans h,
      (((le_max_right _ _).trans (le_max_right _ _)).trans hsize.ages).trans h⟩
  have hsame {s : ℝ} (h : (n:ℝ)^(1-ρ/2) ≤ s) : A s = A₀ s := by
    obtain ⟨h1,h2,h3⟩ := hages h
    exact (hsc S X s h3).1.unique (hA s h1) (hA₀ s h2)
  set N := hor n
  have hα1 : (X.α:ℝ) ≤ 1 := X.α.2.2
  have hNpos : 0 < N := by
    have : 0 < (X.α:ℝ) * N := hhor ▸ Real.rpow_pos_of_pos hn0 _
    exact pos_of_mul_pos_right this ha.le
  have hm₀ : m₀ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hsize.tail
  have hm₁ : m₁ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hsize.tail
  have hNn : N ≤ (n:ℝ)^(6:ℝ) / X.α := by
    rw [le_div_iff₀ ha,mul_comm,hhor]
    exact pw (by linarith)
  have hg1 : g ≤ 1 := by
    have g3 : gapPower a b ≤ 1 := (min_le_left _ _).trans (by linarith [hratio.2.1,hratio.2.2.1])
    have g4 : min (ρ/16) (ζ/8) ≤ 1 := (min_le_left _ _).trans (by linarith)
    have g5 : 0 ≤ min (ρ/16) (ζ/8) := le_min (by linarith) (by linarith)
    exact hg.2.trans ((mul_le_mul_of_nonneg_right g3 g5).trans (by linarith))
  have hWn : A n ^ 2 ≤ n := by
    have h0 := hA n (hages ne).1
    exact (pow_le_pow_left₀ (by linarith [h0.1]) ((hsc S X n (hages ne).2.2).2 _ h0).2 2).trans_eq
      (Real.sq_sqrt hn0.le)
  have hR (j) (hj : j ∈ indices (1-ρ/2) (1-ρ/4) n) :=
    Exchange.Moments.index_radius hn1 (by linarith) hj
  refine (most_regular X (fun j => GoodField X A₀ tₛ (A₀ rs ^ 2 / rs) lam ε₀ C G k κ Z (radius j))
    hNpos.le (fun φ χ hφ hχ lo hi F => hfill lam hlam φ χ hφ hχ Z n le_rfl hm₀ lo hi F)
    (fun j hj Y₀ h => hpath S X A₀ hA₀ lam hlam Y₀ n (radius j) hm₁ (hR j hj).1
      ((hR j hj).2.trans (pw (by linarith))) h none) (fun j hj => ?_) hD₀ hK₁ hK₂ hL₁ hL₂ hNn
    fun o ho => ?_).trans (total_small hε hn1 ((le_max_left _ _).trans hsize.tail)
      (cutOrigins_card X (by exact_mod_cast hn1)))
  · obtain ⟨r1,r2⟩ := hR j hj
    have hj' := hA₀ _ (hages r1).2.1
    refine ⟨hsame r1,hj'.1,by linarith [hsize.room],
      div_le_div_of_nonneg_right (hsize.slack.trans ?_) hd⟩
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.rpow_nonneg hn0.le _) r1 hq.le)
      hc.le).trans ((hsc S X _ (hages r1).2.2).2 _ hj').1
  · obtain ⟨o1,o2,o3⟩ := ho
    have o0 : 0 < X.α * o.1 := (Real.rpow_pos_of_pos hn0 _).trans_le o1
    have o3' : |(o.2:ℝ)| ≤ (n:ℝ)^4 := o3.trans_eq (by norm_cast)
    refine ⟨cutOrigin_mem X o0.le ?_ o3',lists_near_cut hn3 hg1 hWn (sq_nonneg _) hl o3'⟩
    have h1 := mul_le_mul_of_nonneg_left o2 ha.le
    have h2 := pw (show 1+ζ ≤ 2 by linarith)
    rw [show (n:ℝ)^(2:ℝ) = (n:ℝ)^2 by norm_cast] at h2
    have h3 : 0 < (X.α:ℝ) * N := mul_pos ha hNpos
    change (X.α:ℝ) * o.1 ≤ X.α * (N/2) at h1
    linarith

end TetrominoDeposition.Mix
