/-
Le Chen. X09: both conclusions for the changed clocks of one system, when the collection is
right, the changes apply and the single changes do not fail. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.OneSystem
public import TetrominoDeposition.Shells.Lines.Boxed

@[expose] public section
noncomputable section

open Filter Set

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open Diameter (Region)
open Variables (Scales Shape)
open Interior (CostComparison)
open Insertion

variable {S : Scales} {v : ℝ → ℝ} {F : Shape} {B₀ : ℝ}

/-- The least target of a line after n panels. -/
def aim (S : Scales) (r s R : ℝ) (K : ℕ) (l : Datum) (n : ℕ) : ℝ :=
  target (4*R*S.B s) (l.2.2*S.B r) K n

theorem realized (hS : S.Physical v) (hF : F.Valid S v B₀) {D₁ C u ε : ℝ} {κ : ℕ}
    (hD₁ : 0 < D₁) (hu : 1 ≤ u) (hC : 1 ≤ C) (hκ : 1 ≤ κ) (hε : ε ∈ Ioo (0:ℝ) (1/4))
    (cut : ∀ X, RegularAxis X → Cutting X) :
    ∀ᶠ s : ℝ in atTop, 1 ≤ S.W s ∧
      ∀ (a d D δ e H R₀ r t g s₀ β κ₁ G τ β₂ κ₂ θ δ₁ ρ₁ M A u₁ u₂ H₁ H₂ R₁ R₂ w : ℝ)
        (K m k₀ : ℕ) [NeZero K] (l : Fin k₀ → Datum) (Q : Region) (read : Reader)
        (k : Request → Rule) (q : Boxes K m → Request) (o : Boxes K m → Origin) (X : Clock)
        (x : Seeds (Boxes K m)) (J : Finset (Boxes K m)),
      Sized S F (v 0) C u κ d D δ e H D₁ R₀ K r s t g s₀ (3*R₂*S.B s) R₁ β κ₁ G τ β₂ κ₂ θ δ₁ ρ₁ M →
      Levels S F (v 0) C u κ D₁ (g/t+1) A u₁ u₂ H₁ H₂ R₁ R₂ → w ≤ R₀ → Allowed D δ d l →
      (∀ i, ∀ n < K, |(slot S r s d t (l i) n:ℝ)| ≤ m) → Fitted S a s R₀ q o →
      Change Q (points Q read k q o) (act read k q o) →
      (∀ i y z, Insertion.Inside (q i).band (o i) y z → y ∈ Ioo Q.lo Q.hi ∧ z ∈ Q.sites) →
      Right K (pick S r s d t K m) (Test a s (v 0) (S.W r) g d t (face S r d t) (aim S r s R₁ K))
        read k q o X l x J →
      Applies read k q o J X.1 x →
      -- the old estimates
      (∀ i, ∀ m' j n : ℕ, m'+j < K → n < K →
        CostComparison S (v 0) F ε C κ (a+m'*s) (((j:ℝ)+1)*s) (cen S r s d t (l i) n) u X.1) →
      -- the single changes
      (∀ i : Boxes K m, let Z := act read k q o X (x,{i})
        Applies read k q o {i} X.1 x ∧
        Return (v 0) (a+((i.1:ℕ):ℝ)*s+3*s/8) (s/4) (w*S.W s)
          ((if i.2.2 then H₁ else H₂)*S.B s) (round (place S s i)) Z.1 ∧
        CostComparison S (v 0) F ε C κ (a+((i.1:ℕ):ℝ)*s) s (place S s i)
          (if i.2.2 then u₁ else u₂) Z.1) →
        (∀ i, Follows S (v 0) a r d e s₀ (l i) (act read k q o X (x,J)).1) ∧
          Single S (v 0) a r d e s₀ H l (points Q read k q o X (x,J))
            (act read k q o X (x,J)).1 := by
  have hWe : ∀ᶠ s : ℝ in atTop, 1 ≤ S.W s := by
    filter_upwards [Selected.Rally.grows hS] with s hs
    have : S.W s = S.B s*S.B s := by simp [Scales.W,Variables.width,sq]
    rw [this]
    exact one_le_mul_of_one_le_of_one_le hs hs
  filter_upwards [both_on_grid hS hF hD₁ hu hC hκ hε cut,hWe,eventually_gt_atTop 0] with s hb hW hs
  refine ⟨hW,?_⟩
  intro a d D δ e H R₀ r t g s₀ β κ₁ G τ β₂ κ₂ θ δ₁ ρ₁ M A u₁ u₂ H₁ H₂ R₁ R₂ w K m k₀ _ l Q read k
    q o X x J hz hl hw hA hm hq hc hQ hJ happ hold hone
  obtain ⟨b,rfl,hb'⟩ := hJ
  have hG : Grid S r s d t g D δ R₀ K m l :=
    ⟨hs,hW,hS.W_pos hz.posr,hz.posd,hz.post,hz.full,hz.apart,
      (mul_le_mul_of_nonneg_right (by linarith [hz.size]) (by linarith)).trans hz.room',hA,hm⟩
  have hP := hG.placed hq
  let b' : Fin k₀ → ℕ → Bool := fun i n => if h : n < K then b i ⟨n,h⟩ else false
  have hb₁ i {n : ℕ} (hn : n < K) : b' i n = b i ⟨n,hn⟩ := dite_eq_left hn
  let p : Fin k₀ → ℕ → Boxes K m := fun i n => pick S r s d t K m (l i) n (b' i n)
  have hp i {n : ℕ} (hn : n < K) : p i n ∈ picked (pick S r s d t K m) l b :=
    Finset.mem_image.mpr ⟨(i,⟨n,hn⟩),Finset.mem_univ _,by simp [p,hb₁ i hn]⟩
  have hadd := happ.act_adds hQ
  refine hb a d D δ e H R₀ r t g s₀ β κ₁ G τ β₂ κ₂ θ δ₁ ρ₁ M A u₁ u₂ H₁ H₂ R₁ R₂ w K k₀ l X.1 _ _
    (fun i n => (act read k q o X (x,{p i n})).1) (fun i n => round (place S s (p i n))) b'
    X.2 (hc.more hadd) hadd.1 hz hl hw hA ?_ hold ?_ ?_
  · intro y hy
    obtain ⟨j,hj,hin⟩ := points_inside hy
    obtain ⟨⟨i,n⟩,-,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨h₁,h₂⟩ := hG.inside hq n.isLt hin
    exact ⟨i,n,n.isLt,h₁.1.le,by linarith [h₁.2],h₂⟩
  · intro i n hn
    obtain ⟨h₁,h₂⟩ := pick_place hn (hm i n hn) (b' i n)
    obtain ⟨h₃,h₄,h₅⟩ := hone (p i n)
    have h₆ : ((p i n).1:ℕ) = n := h₁
    have h₇ : place S s (p i n) = cen S r s d t (l i) n := h₂
    rw [h₆] at h₄ h₅
    rw [h₇] at h₅
    refine ⟨?_,h₄,h₅,fun y hy z hzt => ?_⟩
    · rw [h₇,abs_sub_comm]
      exact (abs_sub_round _).trans (by norm_num)
    · refine joint_launch happ (hp i hn) h₃ fun j hj hne hin => ?_
      obtain ⟨⟨i',n'⟩,-,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨h₈,h₉⟩ := hP i' n' n'.isLt _ _ _ hin
      have hnn : (n':ℕ) = n := by
        have g₁ : ((n':ℕ):ℝ) < n+1 := by
          refine lt_of_mul_lt_mul_right (a := s) ?_ hs.le
          linarith [h₈.1,hy.2]
        have g₂ : (n:ℝ) < (n':ℕ)+1 := by
          refine lt_of_mul_lt_mul_right (a := s) ?_ hs.le
          linarith [h₈.2,hy.1]
        have g₃ : (n':ℕ) < n+1 := by exact_mod_cast g₁
        have g₄ : n < n'+1 := by exact_mod_cast g₂
        omega
      subst hnn
      have hii : i = i' := by
        by_contra hii
        exact h₉ i hii hzt
      subst hii
      exact hne (by simp [p,b'])
  · intro i j hj
    rw [hb₁ i hj]
    exact hb' i ⟨j,hj⟩

end TetrominoDeposition.Shells.Lines
