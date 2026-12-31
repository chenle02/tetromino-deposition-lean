/-
Le Chen. Proof of `FractionLimits`, step 3: on fixed clocks the score is the largest of finitely
many affine functions of the noise and the reward. The words that enter depend on the clocks only.
-/
module

public import TetrominoDeposition.Mix.PathSum
public import TetrominoDeposition.Mix.NoiseExists

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.Frac

open Graphical Cell

variable {n : Counts} {w : Noise} {r v : ℝ} {s : Time} {y : ℤ}

/-- The score at the slope v and the output y: the largest reward over the backward paths. -/
def value (r : ℝ) (n : Counts) (w : Noise) (v : ℝ) (y : ℤ) (s : Time) : ℝ :=
  sSup ((fun p : List ℤ × ℤ × ℝ => p.2.2 + v * ((p.2.1 : ℝ) - y)) '' noiseRoutes r n w 0 s y)

/-- The words of the backward paths. They depend on the clocks only. -/
def words (n : Counts) (y : ℤ) (s : Time) : Set (List ℤ) := {l | (n,s) ∈ walked 0 s l y}

/-- The reward of one word, affine in the noise and in r. -/
def reward (r : ℝ) (n : Counts) (w : Noise) (v : ℝ) (y : ℤ) (s : Time) (l : List ℤ) : ℝ :=
  collect readAt readAt 0 s l y n w s + r * l.count 0 + v * (l.sum : ℝ)

/-- On quiet clocks the paths are the image of the words. -/
lemma routes_words (hn : regular n) (hq : ∀ i, ¬ ring n i s)
    (hl : ∀ i, leftLim (w i) s = w i s) :
    noiseRoutes r n w 0 s y = (fun l : List ℤ =>
      (l,y + l.sum,collect leftLim readAt 0 s l y n w s + r * l.count 0)) '' words n y s := by
  ext ⟨l,x,q⟩
  constructor
  · intro h
    have h := (route_open hq hl).mp h
    have hA := route_walked hn le_rfl h
    obtain ⟨hx,hr⟩ := route_unique h (walked_route r w hn le_rfl hA)
    exact ⟨l,hA,Prod.ext rfl (Prod.ext hx.symm hr.symm)⟩
  · rintro ⟨l',hA,he⟩
    obtain ⟨rfl,rfl,rfl⟩ : l' = l ∧ y + l'.sum = x ∧ _ = q := by simpa using he
    exact (route_open hq hl).mpr (walked_route r w hn le_rfl hA)

/-- There are finitely many words, and at least one. -/
lemma words_finite (hn : good n) (hq : ∀ i, ¬ ring n i s) :
    (words n y s).Finite ∧ (words n y s).Nonempty := by
  obtain ⟨U,-,hU⟩ := noiseConstruction 0
  have hc : ∀ i, IsCadlag ((0 : Noise) i) := fun i =>
    (continuous_const : Continuous fun _ : Time => (0 : ℝ)).isCadlag
  have hl : ∀ i, leftLim ((0 : Noise) i) s = (0 : Noise) i s := fun i => by
    rcases eq_or_ne s 0 with rfl | h
    · exact leftLim_eq_of_isBot fun _ => bot_le
    · have := nhdsLT_neBot_of_exists_lt ⟨0,pos_iff_ne_zero.mpr h⟩
      exact leftLim_eq_of_tendsto tendsto_const_nhds
  obtain ⟨hf,⟨p,hp,-⟩,-⟩ := (hU n hn 0 hc 0).2.2 0 s bot_le y
  rw [routes_words hn.1 hq hl] at hf hp
  exact ⟨hf.of_finite_image fun l _ l' _ h => congrArg Prod.fst h, image_nonempty.mp ⟨p,hp⟩⟩

/-- The score is a finite maximum of affine functions. -/
theorem value_eq (hn : regular n) (hq : ∀ i, ¬ ring n i s) (hl : ∀ i, leftLim (w i) s = w i s)
    (hc : ∀ l, collect leftLim readAt 0 s l y n w s = collect readAt readAt 0 s l y n w s)
    {A : Finset (List ℤ)} (hA : ∀ l, l ∈ A ↔ l ∈ words n y s) (ne : A.Nonempty) :
    value r n w v y s = A.sup' ne (reward r n w v y s) := by
  have : (fun p : List ℤ × ℤ × ℝ => p.2.2 + v * ((p.2.1 : ℝ) - y)) '' noiseRoutes r n w 0 s y =
      reward r n w v y s '' A := by
    have e : (A : Set (List ℤ)) = words n y s := Set.ext hA
    rw [routes_words hn hq hl, image_image, e]
    refine image_congr fun l _ => ?_
    simp only [reward, hc]
    push_cast
    ring
  rw [value, this, Finset.sup'_eq_csSup_image]

end TetrominoDeposition.Mix.Frac
