/-
Le Chen. Free exchanges link any two windows with one outer word and one inner shape. Book,
Chapter 14.
-/
module

public import TetrominoDeposition.Mix.WindowShared
public import TetrominoDeposition.Mix.BoxWord

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix

open Graphical Cell Competition Relation

variable {m : ℤ} {K : ℕ} {V V' : List Launch}

lemma FreeSwap.symm (h : FreeSwap m K V V') : FreeSwap m K V' V := by
  obtain ⟨A,a,b,D,hp,rfl,rfl⟩ := h
  exact ⟨A,b,a,D,hp.imp Ne.symm And.symm,rfl,rfl⟩

lemma free_front (h : ReflTransGen (FreeSwap m K) V V') (E : List Launch) :
    ReflTransGen (FreeSwap m K) (E ++ V) (E ++ V') := by
  refine ReflTransGen.lift (E ++ ·) (fun _ _ h => ?_) _ _ h
  obtain ⟨A,a,b,D,hp,rfl,rfl⟩ := h
  exact ⟨E ++ A,a,b,D,hp,by simp,by simp⟩

lemma free_back (h : ReflTransGen (FreeSwap m K) V V') (E : List Launch) :
    ReflTransGen (FreeSwap m K) (V ++ E) (V' ++ E) := by
  refine ReflTransGen.lift (· ++ E) (fun _ _ h => ?_) _ _ h
  obtain ⟨A,a,b,D,hp,rfl,rfl⟩ := h
  exact ⟨A,a,b,D ++ E,hp,by simp,by simp⟩

/-- An outer letter passes a list of inner letters. -/
lemma outer_pass {z : Launch} (hz : boxCode m K z = none) (X : List (Label (K+1)))
    (E : List Launch) : ReflTransGen (FreeSwap m K) (z :: (boxLaunches m K X ++ E))
      (boxLaunches m K X ++ z :: E) := by
  induction X with
  | nil => exact .refl
  | cons x X ih =>
    refine .head ⟨[],z,decode (m+1) x,_,.inl ?_,rfl,rfl⟩ (free_front ih [_])
    rw [hz,code_decode]
    simp

/-- The inner letters can be moved in front of the outer ones. -/
lemma sort_window (V : List Launch) : ReflTransGen (FreeSwap m K) V
    (boxLaunches m K (boxPart m K V) ++ outerPart m K V) := by
  induction V with
  | nil => exact .refl
  | cons z V ih =>
    have h := free_front ih [z]
    rcases hz : boxCode m K z with _|a
    · have h₁ : boxPart m K (z :: V) = boxPart m K V := by simp [boxPart,hz]
      have h₂ : outerPart m K (z :: V) = z :: outerPart m K V := by simp [outerPart,hz]
      rw [h₁,h₂]
      exact h.trans (outer_pass hz _ _)
    · have h₁ : boxPart m K (z :: V) = a :: boxPart m K V := by simp [boxPart,hz]
      have h₂ : outerPart m K (z :: V) = outerPart m K V := by simp [outerPart,hz]
      rw [h₁,h₂]
      have h₃ : boxLaunches m K (a :: boxPart m K V) = z :: boxLaunches m K (boxPart m K V) := by
        simp [boxLaunches,decode_code hz]
      rw [h₃]
      exact h

/-- A permutation of stays is a chain of exchanges. -/
lemma perm_swaps {X Y : List (Label (K+1))} (h : X.Perm Y) : (∀ a ∈ X, a.2 = false) →
    ReflTransGen (FreeSwap m K) (boxLaunches m K X) (boxLaunches m K Y) := by
  induction h with
  | nil => exact fun _ => .refl
  | cons x _ ih => exact fun hx => free_front (ih fun a ha => hx a (List.mem_cons_of_mem _ ha)) [_]
  | swap x y l =>
    exact fun hx => .single ⟨[],decode (m+1) y,decode (m+1) x,_,
      .inr ⟨hx y (by simp),hx x (by simp)⟩,rfl,rfl⟩
  | trans h₁ _ ih₁ ih₂ => exact fun hx => (ih₁ hx).trans (ih₂ fun a ha => hx a (h₁.mem_iff.2 ha))

lemma stays_perm {M N : ℕ} (f : Fin M → ZMod (K+1)) (g : Fin N → ZMod (K+1))
    (h : tally f = tally g) : (stays f).Perm (stays g) := by
  refine List.perm_iff_count.2 fun a => ?_
  obtain ⟨i,_|_⟩ := a
  · have key {N : ℕ} (f : Fin N → ZMod (K+1)) : (stays f).count (i,false) = tally f i := by
      rw [← stays_count f i,List.count]
      refine List.countP_congr fun a ha => ?_
      have := stays_flat f a ha
      obtain ⟨j,e⟩ := a
      simp_all
    rw [key,key,h]
  · have key {N : ℕ} (f : Fin N → ZMod (K+1)) : (stays f).count (i,true) = 0 :=
      List.count_eq_zero.2 fun ha => by simpa using stays_flat f _ ha
    rw [key,key]

/-- Two inner words of one shape are linked. -/
lemma shape_swaps (t : List (ZMod (K+1) × (ZMod (K+1) → ℕ))) :
    ∀ (X Y : List (Label (K+1))), (shape X).2 = t → shape X = shape Y →
      ReflTransGen (FreeSwap m K) (boxLaunches m K X) (boxLaunches m K Y) := by
  have one {N : ℕ} (f : Fin N → ZMod (K+1)) : shape (stays f) = (tally f,[]) := by
    have := shape_stays f []
    simpa [shape] using this
  have two {N : ℕ} (f : Fin N → ZMod (K+1)) (i : ZMod (K+1)) (Z : List (Label (K+1))) :
      shape (stays f ++ (i,true) :: Z) = (tally f,(i,(shape Z).1) :: (shape Z).2) := by
    rw [shape_stays]
    simp [shape]
  induction t with
  | nil =>
    intro X Y ht h
    rcases split_word X with ⟨M,f,rfl⟩|⟨M,f,i,Z,rfl⟩
    swap
    · simp [two] at ht
    rcases split_word Y with ⟨N,g,rfl⟩|⟨N,g,j,Z',rfl⟩
    swap
    · simp [one,two] at h
    rw [one,one] at h
    exact perm_swaps (stays_perm f g (congrArg Prod.fst h)) (stays_flat f)
  | cons q t ih =>
    intro X Y ht h
    rcases split_word X with ⟨M,f,rfl⟩|⟨M,f,i,Z,rfl⟩
    · simp [one] at ht
    rcases split_word Y with ⟨N,g,rfl⟩|⟨N,g,j,Z',rfl⟩
    · simp [one,two] at h
    rw [two] at ht
    rw [two,two] at h
    simp only [Prod.mk.injEq,List.cons.injEq] at h
    obtain ⟨h₁,⟨rfl,h₂⟩,h₃⟩ := h
    have hf := perm_swaps (m:=m) (stays_perm f g h₁) (stays_flat f)
    have hz := ih Z Z' (List.cons.inj ht).2 (Prod.ext h₂ h₃)
    have e (A B : List (Label (K+1))) : boxLaunches m K (A ++ (i,true) :: B) =
        boxLaunches m K A ++ [decode (m+1) (i,true)] ++ boxLaunches m K B := by
      simp [boxLaunches]
    rw [e,e]
    exact (free_front hz _).trans (free_back (free_back hf _) _)

/-- **mix_swap.** One outer word and one inner shape: the windows are linked. -/
theorem mix_swap : MixSwap := by
  intro m K V V' ho hs
  have back : ReflTransGen (FreeSwap m K) (boxLaunches m K (boxPart m K V') ++ outerPart m K V')
      V' := by
    have h := ReflTransGen.swap _ _ (sort_window (m:=m) (K:=K) V')
    exact ReflTransGen.mono (fun _ _ h => FreeSwap.symm h) _ _ h
  refine (sort_window V).trans (.trans ?_ back)
  rw [ho]
  exact free_back (shape_swaps _ _ _ rfl hs) _

end TetrominoDeposition.Mix
