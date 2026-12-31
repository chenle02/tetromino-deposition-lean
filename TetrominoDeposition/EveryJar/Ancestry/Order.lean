/-
Le Chen. S:jar-parent. Rewind at the later of two last covers. This
strictly shortens at least one query and acts monotonically on both sites.
-/
module

public import TetrominoDeposition.EveryJar.Ancestry.Trace

@[expose] public section
noncomputable section

set_option autoImplicit false
open Set

namespace TetrominoDeposition.EveryJar.Ancestry
open Graphical

variable {n : Counts} {b : Marks} {x y z r : ℤ} {w w' : Set Time} {k m : ℕ}

lemma Line.unique (hn : regular n) (h : Line n b y w k x) (h' : Line n b y w m z) :
    x = z := by
  induction h generalizing m z with
  | stop no =>
    cases h' with
    | stop => rfl
    | step l => exact (no _ l.mem l.covers).elim
  | step l _ ih =>
    cases h' with
    | stop no => exact (no _ l.mem l.covers).elim
    | step l' h' =>
      obtain ⟨rfl, rfl, rfl⟩ := l.unique hn l'
      exact ih h'

lemma Line.window (h : Line n b y w k x)
    (same : ∀ u, cover n b y u → (u ∈ w ↔ u ∈ w')) : Line n b y w' k x := by
  cases h with
  | stop no => exact .stop fun v hv hc => no v ((same v hc).mpr hv) hc
  | step l h =>
    exact .step ⟨(same _ l.covers).mp l.mem, l.fire, l.hit,
      fun v hv hc => l.maximal v ((same v hc).mpr hv) hc⟩ h

/-- Read a firing simultaneously at any site with no later cover.
A written site consumes one decision, even if the chosen offset is a stay. -/
lemma Line.rewind (hn : regular n) (h : Line n b y w k x)
    {u : Time} {a : ℤ} {g : Mark} (hu : u ∈ w) (hf : fires n b a u g)
    (down : Ioo 0 u ⊆ w) (last : ∀ v ∈ w, cover n b y v → v ≤ u) :
    ∃ i ≤ k, (y-a ∈ footprint g → i < k) ∧
      Line n b (jarParent a g (shift a (jarValue n b false u)) y) (Ioo 0 u) i x := by
  unfold jarParent
  split
  · next hit =>
      have l : Last n b y w u a g := ⟨hu, hf, hit, last⟩
      cases h with
      | stop no => exact (no _ hu l.covers).elim
      | step l' h' =>
        obtain ⟨rfl,rfl,rfl⟩ := l.unique hn l'
        exact ⟨_, Nat.le_succ _, fun _ => Nat.lt_succ_self _, h'⟩
  · next miss =>
      refine ⟨k, le_rfl, fun hh => (miss hh).elim, h.window ?_⟩
      rintro v hc
      refine ⟨fun hv => ⟨?_, (last v hv hc).lt_of_ne ?_⟩, fun hv => down hv⟩
      · obtain ⟨_,_,fire,_⟩ := hc
        exact fire.1.1
      · rintro rfl
        obtain ⟨_,_,fire,hit⟩ := hc
        obtain ⟨rfl,rfl⟩ := same_launch hn hf fire
        exact miss hit

private lemma Line.head (h : Line n b y w k x) :
    (x = y ∧ ∀ v ∈ w, ¬cover n b y v) ∨ ∃ u a g, Last n b y w u a g := by
  cases h with
  | stop no => exact .inl ⟨rfl, no⟩
  | step l => exact .inr ⟨_,_,_,l⟩

private lemma joint_head (h : Line n b y w k x) (h' : Line n b r w m z) :
    (x = y ∧ z = r) ∨
    ∃ u ∈ w, ∃ a g, fires n b a u g ∧ (y-a ∈ footprint g ∨ r-a ∈ footprint g) ∧
      (∀ v ∈ w, cover n b y v → v ≤ u) ∧ (∀ v ∈ w, cover n b r v → v ≤ u) := by
  rcases h.head with ⟨he,no⟩ | ⟨u,a,g,l⟩ <;>
    rcases h'.head with ⟨he',no'⟩ | ⟨v,a',g',l'⟩
  · exact .inl ⟨he,he'⟩
  · exact .inr ⟨v,l'.mem,a',g',l'.fire,.inr l'.hit,
      fun s hs hcov => (no s hs hcov).elim,l'.maximal⟩
  · exact .inr ⟨u,l.mem,a,g,l.fire,.inl l.hit,l.maximal,
      fun s hs hcov => (no' s hs hcov).elim⟩
  · rcases le_total u v with huv | hvu
    · exact .inr ⟨v,l'.mem,a',g',l'.fire,.inr l'.hit,
        fun s hs hcov => (l.maximal s hs hcov).trans huv,l'.maximal⟩
    · exact .inr ⟨u,l.mem,a,g,l.fire,.inl l.hit,l.maximal,
        fun s hs hcov => (l'.maximal s hs hcov).trans hvu⟩

lemma Line.ordered (hn : regular n) (h : Line n b y w k x) (h' : Line n b r w m z)
    (hyr : y ≤ r) (down : ∀ u ∈ w, Ioo 0 u ⊆ w) : x ≤ z := by
  suffices aux : ∀ budget : ℕ, k + m < budget → x ≤ z from aux _ (Nat.lt_succ_self _)
  intro budget
  induction budget generalizing w k m y r with
  | zero => omega
  | succ budget ih =>
    intro hb
    rcases joint_head h h' with ⟨rfl,rfl⟩ | ⟨u,hu,a,g,hf,hit,hy,hr⟩
    · exact hyr
    obtain ⟨i,hi,hi',li⟩ := h.rewind hn hu hf (down _ hu) hy
    obtain ⟨j,hj,hj',lj⟩ := h'.rewind hn hu hf (down _ hu) hr
    apply ih li lj ((parent_rule g _).2.2.2.2.2 a hyr)
    · exact fun _ hv _ hs => ⟨hs.1, hs.2.trans hv.2⟩
    · rcases hit with ha | ha
      · have := hi' ha
        omega
      · have := hj' ha
        omega

end TetrominoDeposition.EveryJar.Ancestry
