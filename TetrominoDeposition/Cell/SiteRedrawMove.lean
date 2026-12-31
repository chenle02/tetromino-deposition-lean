/-
Le Chen. Site redraw proof, displacement on words: a path that moves far uses a long chain of
launches, so the depth test also bounds how far a path goes. With the replay of one path, the
new site is near the old one. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.SiteRedrawWalk
public import TetrominoDeposition.Cell.ReplayField

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {U V : List Letter} {x k q : ℤ}

/-- A shorter chain is contained in a longer one. -/
lemma deep_le {m l : ℕ} (hml : m ≤ l) (h : deep l x U) : deep m x U := by
  induction m generalizing l x U with
  | zero => trivial
  | succ m ih =>
    obtain ⟨l,rfl⟩ : ∃ l', l = l'+1 := ⟨l-1,by omega⟩
    obtain ⟨A,z,B,e,j,hj,hz,c,hc,d⟩ := h
    exact ⟨A,z,B,e,j,hj,hz,c,hc,ih (by omega) d⟩

/-- A path that ends m sites away uses a chain of m launches. -/
lemma Walk.deep_far (h : Walk U x k q) : deep (k-x).natAbs x U := by
  induction h with
  | nil x => simp [deep]
  | skip hz w ih => exact deep_cons _ _ _ ih
  | stay hz w ih => exact deep_cons _ _ _ ih
  | @move W z x x' k q hz hb hx w ih =>
    have d : deep ((k-x').natAbs + 1) x (z :: W) := by
      refine ⟨[],z,W,rfl,0,by simp,by omega,x'-x,Finset.mem_Icc.2 (by omega),?_⟩
      have e : x - 0 + (x' - x) = x' := by ring
      rw [e]; exact ih
    exact deep_le (by omega) d

/-- Without a chain of K launches from x, a path from x stays within K sites. -/
lemma Walk.near {K : ℕ} (h : Walk U x k q) (hU : U.Sublist V) (hK : ¬ deep K x V) :
    |k - x| < (K:ℤ) := by
  by_contra hc
  refine hK (deep_sublist hU K x (deep_le ?_ h.deep_far))
  rw [not_lt, Int.abs_eq_natAbs] at hc
  omega

/-- Deleting the marked letters does not raise a height. -/
lemma kept_le (W : List (Letter × Bool)) (f : Profile ℝ) (i : ℤ) :
    (keptOf W).foldr readRow f i ≤ (allOf W).foldr readRow f i := by
  induction W generalizing i with
  | nil => exact le_rfl
  | cons z W ih =>
    obtain ⟨z,e⟩ := z
    have e₁ : allOf ((z,e) :: W) = z :: allOf W := rfl
    rw [e₁, List.foldr_cons]
    cases e with
    | false =>
      have e₂ : keptOf ((z,false) :: W) = z :: keptOf W := rfl
      rw [e₂, List.foldr_cons]
      exact mono_row z (fun j => ih j) i
    | true =>
      have e₂ : keptOf ((z,true) :: W) = keptOf W := rfl
      rw [e₂]
      exact (ih i).trans (readRow_le z _ i)

/-- The replay of one path, with the displacement. The word above the observation is
A, then R, then L, latest first. Only R differs between the two fields, and only in
marked letters, which lie in S. No site of S starts a chain of K launches in the word
R L of either field. The old height above R is at most m on S, and the new height
below R is at least m₀ on S. Then the old site i is reached in the new word with no
less score, or i is within K of a site j of S and the new word reaches a site k within
K of j, where the total is at least the old total at i less m - m₀. -/
theorem site_replay_near (S : Set ℤ) {A R R' L : List (Letter × Bool)} {m m₀ : ℝ} {i : ℤ}
    {K : ℕ} (hA : ∀ z ∈ A, z.2 = false) (hL : ∀ z ∈ L, z.2 = false)
    (hS : ∀ z ∈ R, z.2 = true → z.1.1 ∈ S) (hk : keptOf R = keptOf R') (f g : Profile ℝ)
    (dR : ∀ j ∈ S, ¬ deep K j (allOf (R ++ L))) (dR' : ∀ j ∈ S, ¬ deep K j (allOf (R' ++ L)))
    (hm : ∀ j ∈ S, (allOf (R ++ L)).foldr readRow f j ≤ m)
    (h0 : ∀ j ∈ S, m₀ ≤ (allOf L).foldr readRow g j) (h : Walk (allOf (A ++ (R ++ L))) x i q) :
    (∃ q' : ℤ, q ≤ q' ∧ Walk (allOf (A ++ (R' ++ L))) x i q') ∨
      ∃ j ∈ S, |i - j| < (K:ℤ) ∧ ∃ k q' : ℤ, Walk (allOf (A ++ (R' ++ L))) x k q' ∧
        |k - j| < (K:ℤ) ∧ (q:ℝ) + f i - (m - m₀) ≤ (q':ℝ) + g k := by
  rcases h.first_marked with w | ⟨T₁,z,T₂,q₁,q₂,e,hq,w₁,w₂⟩
  · rw [keptOf_append, keptOf_append, hk, ← keptOf_append, ← keptOf_append] at w
    exact .inl w.insert
  · have no : ∀ {l : List (Letter × Bool)}, (∀ v ∈ l, v.2 = false) → (z,true) ∉ l :=
      fun hl hz => absurd (hl _ hz) (by simp)
    -- the cut lies in R
    obtain ⟨R₁,R₂,rfl,rfl,rfl⟩ : ∃ R₁ R₂, T₁ = A ++ R₁ ∧ T₂ = R₂ ++ L ∧
        R = R₁ ++ (z,true) :: R₂ := by
      obtain ⟨C,h₁,h₂⟩ : ∃ C, T₁ = A ++ C ∧ R ++ L = C ++ (z,true) :: T₂ := by
        rcases List.append_eq_append_iff.1 e with ⟨C,h₁,h₂⟩ | ⟨C,h₁,h₂⟩
        · exact ⟨C,h₁,h₂⟩
        · cases C with
          | nil => exact ⟨[],by simpa using h₁.symm,by simpa using h₂.symm⟩
          | cons c C =>
            rw [List.cons_append, List.cons.injEq] at h₂
            exact absurd (by rw [h₁, h₂.1]; simp) (no hA)
      rcases List.append_eq_append_iff.1 h₂ with ⟨D,-,h₄⟩ | ⟨D,h₃,h₄⟩
      · exact absurd (by rw [h₄]; simp) (no hL)
      · cases D with
        | nil =>
          rw [List.nil_append] at h₄
          exact absurd (by rw [← h₄]; simp) (no hL)
        | cons c D =>
          rw [List.cons_append, List.cons.injEq] at h₄
          exact ⟨C,D,h₁,h₄.2,by rw [h₃, h₄.1]⟩
    have hz : z.1 ∈ S := hS (z,true) (by simp) rfl
    rw [keptOf_append] at hk
    obtain ⟨R₁',R₂',rfl,e₁,-⟩ := keptOf_split hk.symm
    rw [keptOf_append, ← e₁, ← keptOf_append] at w₁
    obtain ⟨r,hr,w₁'⟩ := w₁.insert
    obtain ⟨k,p',w₂',e₂⟩ := exists_walk (allOf (R₂' ++ L)) g z.1
    have n₁ := w₂.near (V := allOf (R₁ ++ (z,true) :: R₂ ++ L))
      (by rw [List.append_assoc, allOf_append R₁]; exact List.sublist_append_right _ _) (dR _ hz)
    have n₂ := w₂'.near (V := allOf (R₁' ++ R₂' ++ L))
      (by rw [List.append_assoc, allOf_append R₁']; exact List.sublist_append_right _ _)
      (dR' _ hz)
    refine .inr ⟨z.1,hz,n₁,k,r+p',?_,n₂,?_⟩
    · have := w₁'.append w₂'
      rw [← allOf_append] at this
      simpa only [List.append_assoc] using this
    · have b₁ := w₂.le_fold f
      have b₂ : (allOf ((z,true) :: (R₂ ++ L))).foldr readRow f z.1 ≤ m := by
        refine le_trans ?_ (hm _ hz)
        rw [List.append_assoc, allOf_append R₁, List.foldr_append]
        exact fold_le _ _ _
      have b₃ : m₀ ≤ (p':ℝ) + g k := by
        rw [← e₂, allOf_append, List.foldr_append]
        exact (h0 _ hz).trans (fold_le _ _ _)
      have hr' : (q₁:ℝ) ≤ r := by exact_mod_cast hr
      rw [hq]
      push_cast
      linarith

end Competition

end TetrominoDeposition.Cell
