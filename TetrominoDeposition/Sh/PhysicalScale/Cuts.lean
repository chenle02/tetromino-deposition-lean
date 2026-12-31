/-
Le Chen. II, Chapter 20. Adapted from Cell.PhysicalModulusTarget,
PhysicalConfinementTarget, StripPathUnique and PhysicalModulusCuts for the length reward.
-/
module

public import TetrominoDeposition.Sh.PhysicalScale.Words

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal Classical

namespace TetrominoDeposition.Sh.PhysicalScale

open Graphical Cell Endgame
open Cell.PhysicalModulus Cell.PhysicalScaleRatio

def sqModOrdCut (n : Counts) (b : Marks) (s t : Time) (cs : List ℤ) (x y q : ℤ)
    (r : Time) (p : ℤ) : Prop :=
  ∃ (l es : List ℤ) (dB dA : ℤ),
    word n b r y (Ioc r t) l p dB ∧
    word n b s p (Ioc s r) es x dA ∧
    cs = l ++ es ∧ q = dA + dB

def sqModCutPos (n : Counts) (b : Marks) (s t : Time) (cs : List ℤ) (x y q : ℤ)
    (r : Time) (e : Bool) (p : ℤ) : Prop :=
  match e with
  | false => sqModOrdCut n b s t cs x y q r p
  | true =>
      (r = s ∧ sqModOrdCut n b s t cs x y q r p) ∨
      (∃ r₀ : Time, s ≤ r₀ ∧ r₀ < r ∧
        ∀ r' : Time, r₀ ≤ r' → r' < r → s ≤ r' →
          sqModOrdCut n b s t cs x y q r' p)

def sqModObjSet (n : Counts) (b : Marks) (w D : Time) (v0 Bs τ z : ℝ) : Set ℝ :=
  {u : ℝ | ∃ (x y q : ℤ) (cs : List ℤ) (r : Time) (e : Bool) (p : ℤ),
    word n b w y (Ioc w (w + D)) cs x q ∧
    |(y : ℝ) - z| ≤ Bs ^ 2 ∧
    r ∈ Icc w (w + D) ∧
    sqModCutPos n b w (w + D) cs x y q r e p ∧
    u = ((q : ℝ) - (D : ℝ) * v0) / Bs + τ * (|(p : ℝ) - (y : ℝ)| / Bs ^ 2)}

def sqInPhysicalStrip (n : Counts) (a : Marks) (w t : Time) (z b ζ : ℝ)
    (cs : List ℤ) (x y q : ℤ) : Prop :=
  ∀ (r : Time) (e : Bool) (p : ℤ), r ∈ Icc w (w + t) →
    sqModCutPos n a w (w + t) cs x y q r e p →
    |(p : ℝ) - z - modBackAge w t r * b ^ 2 / (t : ℝ)| ≤ 4 * ζ * b ^ 2

def sqPhysicalStripValues (n : Counts) (a : Marks) (w t : Time) (z v₀ b ζ K : ℝ) : Set ℝ :=
  insert (-K) {u | ∃ (x y q : ℤ) (cs : List ℤ),
    word n a w y (Ioc w (w + t)) cs x q ∧
    sqInPhysicalStrip n a w t z b ζ cs x y q ∧
    u = ((q : ℝ) - (t : ℝ) * v₀) / b}

namespace Modulus
open Cell.Chord

lemma same_length {n : Counts} {b : Bits} {s : Time} {w : Set Time}
    {x y z q d : ℤ} {l cs : List ℤ} (h : Route n (marks b) s y w l x q)
    (h' : Route n (marks b) s y w cs z d)
    {e f : List ℤ} (he : l ++ e = cs ++ f) : l.length = cs.length := by
  induction h generalizing cs z d with
  | stop no =>
    cases h' with
    | stop => rfl
    | step ht hf hh => exact (no _ ht ⟨_,_,hf,hh⟩).elim
  | @step y w u i g c l x q hu hf hh hl hc _ ih =>
    cases h' with
    | stop no => exact (no _ hu ⟨_,_,hf,hh⟩).elim
    | @step _ _ v i' g' c' l' z d' hv hf' hh' hl' hc' ht' =>
      have ht := le_antisymm (hl' _ hu ⟨_,_,hf,hh⟩) (hl _ hv ⟨_,_,hf',hh'⟩)
      subst v
      have hi : y = i := sub_eq_zero.mp (Finset.mem_singleton.mp
        (fits_launch (cell_fit b) hf hh hc).1)
      have hi' : y = i' := sub_eq_zero.mp (Finset.mem_singleton.mp
        (fits_launch (cell_fit b) hf' hh' hc').1)
      subst i i'
      have hg : g = g' := hf.2.symm.trans hf'.2
      subst g'
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl,he⟩ := he
      simp only [List.length_cons,ih ht' he]

lemma prefix_agree {n : Counts} {b : Marks} {s : Time} {w : Set Time}
    {x y z q d : ℤ} {l cs : List ℤ} (h : word n b s y w l x q)
    (h' : word n b s y w cs z d)
    {e f : List ℤ} (he : l ++ e = cs ++ f) : x = z ∧ q = d := by
  obtain ⟨⟨_,hl⟩,rfl⟩ := h
  obtain ⟨⟨_,hc⟩,rfl⟩ := h'
  exact ⟨(StripPath.agree (b := Sh.full) hl hc he).1,
    by rw [same_length (b := Sh.full) hl hc he]⟩

end Modulus

lemma sqRoute_empty_window {n : Counts} {b : Marks} {s : Time} {w : Set Time}
    {x y q : ℤ} {cs : List ℤ} (hw : w = ∅) (h : word n b s y w cs x q) :
    cs = [] ∧ x = y ∧ q = 0 := by
  obtain ⟨⟨_,hr⟩,rfl⟩ := h
  obtain ⟨rfl,rfl,_⟩ := PhysicalModulus.route_empty_window hw hr
  exact ⟨rfl,rfl,rfl⟩

lemma sqModOrdCut_of_route {n : Counts} {b : Marks} {s r t : Time}
    {cs : List ℤ} {x y q : ℤ}
    (hsr : s ≤ r) (hrt : r ≤ t) (h : word n b s y (Ioc s t) cs x q) :
    ∃ p : ℤ, sqModOrdCut n b s t cs x y q r p := by
  obtain ⟨z, l, es, dA, dB, hl, he, hcs, hq⟩ := split_word hsr hrt h
  exact ⟨z, l, es, dB, dA, hl, he, hcs, hq⟩

lemma sqModOrdCut_unique_at {n : Counts} {bm : Marks} {s r t : Time}
    {cs : List ℤ} {x y q p₁ p₂ : ℤ}
    (h₁ : sqModOrdCut n bm s t cs x y q r p₁)
    (h₂ : sqModOrdCut n bm s t cs x y q r p₂) : p₁ = p₂ := by
  obtain ⟨l₁, es₁, dB₁, dA₁, hl₁, he₁, hcs₁, hq₁⟩ := h₁
  obtain ⟨l₂, es₂, dB₂, dA₂, hl₂, he₂, hcs₂, hq₂⟩ := h₂
  have hcat : l₁ ++ es₁ = l₂ ++ es₂ := by rw [← hcs₁, ← hcs₂]
  have ha := Modulus.prefix_agree hl₁ hl₂ hcat
  exact ha.1

lemma sqModOrdCut_at_right {n : Counts} {b : Marks} {s t : Time}
    {cs : List ℤ} {x y q p : ℤ}
    (hcut : sqModOrdCut n b s t cs x y q t p) : p = y := by
  obtain ⟨l, es, dB, dA, hl, he, hcs, hq⟩ := hcut
  have hne : (Ioc t t : Set Time) = ∅ := by simp
  exact (sqRoute_empty_window hne hl).2.1

lemma sqModOrdCut_at_left {n : Counts} {b : Marks} {s t : Time}
    {cs : List ℤ} {x y q p : ℤ}
    (hcut : sqModOrdCut n b s t cs x y q s p) : p = x := by
  obtain ⟨l, es, dB, dA, hl, he, hcs, hq⟩ := hcut
  have hne : (Ioc s s : Set Time) = ∅ := by simp
  obtain ⟨he_nil, hxp, _⟩ := sqRoute_empty_window hne he
  exact hxp.symm

lemma sqModCutPos_true_cases {n : Counts} {b : Marks} {s t : Time} {cs : List ℤ}
    {x y q p : ℤ} {r : Time}
    (h : sqModCutPos n b s t cs x y q r true p) :
    (r = s ∧ sqModOrdCut n b s t cs x y q r p) ∨
      (∃ r₀ : Time, s ≤ r₀ ∧ r₀ < r ∧
        ∀ r' : Time, r₀ ≤ r' → r' < r → s ≤ r' →
          sqModOrdCut n b s t cs x y q r' p) := by
  exact h

end TetrominoDeposition.Sh.PhysicalScale
