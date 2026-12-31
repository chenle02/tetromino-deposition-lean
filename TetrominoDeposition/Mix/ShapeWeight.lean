/-
Le Chen. The mass of all shapes with a weight that is a product over the runs. A weight whose
mean over the words of each length is at most K costs in total at most K exp(L α h (K-1)).
Used for the regular event of the slab move.
-/
module

public import TetrominoDeposition.Mix.ShapeMove
public import Mathlib.Algebra.Order.Antidiag.Pi

@[expose] public section
noncomputable section

open Finset

namespace TetrominoDeposition.Mix

open Graphical Cell

section Runs

variable {ι : Type*} {φ ψ : (ι → ℕ) → ℝ} {a K : ℝ}

/-- The product of the weight over all runs of the shape. -/
def runWeight (φ : (ι → ℕ) → ℝ) (σ : Shape ι) : ℝ := φ σ.1 * (σ.2.map fun p => φ p.2).prod

lemma runWeight_nonneg (h : ∀ n, 0 ≤ φ n) (σ : Shape ι) : 0 ≤ runWeight φ σ := by
  refine mul_nonneg (h _) (List.prod_nonneg fun x hx => ?_)
  obtain ⟨p,-,rfl⟩ := List.mem_map.1 hx
  exact h _

lemma runWeight_congr (σ : Shape ι) (h₀ : φ σ.1 = ψ σ.1) (h : ∀ p ∈ σ.2, φ p.2 = ψ p.2) :
    runWeight φ σ = runWeight ψ σ := by
  unfold runWeight
  rw [h₀,List.map_congr_left h]

lemma runWeight_exp (g : (ι → ℕ) → ℝ) (σ : Shape ι) :
    runWeight (fun n => Real.exp (g n)) σ =
      Real.exp (g σ.1 + (σ.2.map fun p => g p.2).sum) := by
  obtain ⟨n,t⟩ := σ
  unfold runWeight
  rw [Real.exp_add]
  congr 1
  induction t with
  | nil => simp
  | cons p t ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,Real.exp_add] at ih ⊢
    rw [ih]

lemma one_le_runs (h : ∀ n, 1 ≤ φ n) (t : List (ι × (ι → ℕ))) :
    1 ≤ (t.map fun p => φ p.2).prod := by
  induction t with
  | nil => simp
  | cons p t ih =>
    rw [List.map_cons,List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (h _) ih

/-- When all weights are at least one, each run alone is a lower bound. -/
lemma le_runWeight (h : ∀ n, 1 ≤ φ n) (σ : Shape ι) :
    φ σ.1 ≤ runWeight φ σ ∧ ∀ p ∈ σ.2, φ p.2 ≤ runWeight φ σ := by
  obtain ⟨n,t⟩ := σ
  have h₀ (n) : 0 ≤ φ n := zero_le_one.trans (h n)
  refine ⟨le_mul_of_one_le_right (h₀ _) (one_le_runs h t),fun p hp => ?_⟩
  refine le_trans ?_ (le_mul_of_one_le_left (zero_le_one.trans (one_le_runs h t)) (h n))
  induction t with
  | nil => simp at hp
  | cons b t ih =>
    rw [List.map_cons,List.prod_cons]
    rcases List.mem_cons.1 hp with rfl|hp
    · exact le_mul_of_one_le_right (h₀ _) (one_le_runs h t)
    · exact (ih hp).trans (le_mul_of_one_le_left (zero_le_one.trans (one_le_runs h t)) (h _))

lemma sum_le_of_cover {A B : Type*} (F : Finset A) (Q : Finset B) (j : B → A) (f : A → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hj : Function.Injective j) (hF : ∀ x ∈ F, ∃ y ∈ Q, j y = x) :
    ∑ x ∈ F, f x ≤ ∑ y ∈ Q, f (j y) := by
  classical
  rw [← sum_image (f:=f) (g:=j) fun _ _ _ _ h => hj h]
  exact sum_le_sum_of_subset_of_nonneg (fun x hx => mem_image.2 (hF x hx)) fun x _ _ => hf x

variable [Fintype ι] [DecidableEq ι]

/-- The mean of the weight over all words of any fixed length is at most K. -/
def RunBound (φ : (ι → ℕ) → ℝ) (K : ℝ) : Prop :=
  ∀ N : ℕ, ∑ f : Fin N → ι, φ (tally f) ≤ K*(Fintype.card ι:ℝ)^N

lemma runs_sum (φ : (ι → ℕ) → ℝ) (N : ℕ) :
    ∑ n ∈ piAntidiag univ N, (arrange N n:ℝ)*φ n = ∑ f : Fin N → ι, φ (tally f) := by
  rw [← sum_fiberwise_of_maps_to (s:=univ) (t:=piAntidiag univ N)
    (g:=fun f : Fin N → ι => tally f)
    (fun f _ => mem_piAntidiag.2 ⟨tally_total f,fun _ _ => mem_univ _⟩)]
  refine sum_congr rfl fun n _ => ?_
  have h₁ : ∑ f ∈ univ.filter (fun f : Fin N → ι => tally f = n), φ (tally f) =
      ∑ f ∈ univ.filter (fun f : Fin N → ι => tally f = n), φ n :=
    sum_congr rfl fun f hf => by rw [(mem_filter.1 hf).2]
  rw [h₁,sum_const,nsmul_eq_mul]
  congr 2

def shapeSize (σ : Shape ι) : ℕ := stayCount σ.1 σ.2 + σ.2.length

def firstWeight (a : ℝ) (φ : (ι → ℕ) → ℝ) (n : ι → ℕ) : ℝ :=
  (1-a)^(∑ i, n i) * (arrange (∑ i, n i) n * φ n)

def fullWeight (a : ℝ) (φ : (ι → ℕ) → ℝ) (σ : Shape ι) : ℝ :=
  a^σ.2.length * (1-a)^stayCount σ.1 σ.2 * shapeCard σ.1 σ.2 * runWeight φ σ

lemma fullWeight_nil (n : ι → ℕ) : fullWeight a φ (n,[]) = firstWeight a φ n := by
  simp [fullWeight,firstWeight,stayCount,shapeCard,runWeight,mul_assoc]

lemma fullWeight_cons (n n' : ι → ℕ) (i : ι) (t : List (ι × (ι → ℕ))) :
    fullWeight a φ (n,(i,n') :: t) = firstWeight a φ n * (a * fullWeight a φ (n',t)) := by
  simp only [fullWeight,firstWeight,stayCount,shapeCard,runWeight,List.length_cons,List.map_cons,
    List.sum_cons,List.prod_cons,pow_add,pow_succ,Nat.cast_mul]
  ring

lemma fullWeight_nonneg (h0 : 0 ≤ a) (h1 : a ≤ 1) (h : ∀ n, 0 ≤ φ n) (σ : Shape ι) :
    0 ≤ fullWeight a φ σ := by
  have : 0 ≤ 1-a := by linarith
  have := runWeight_nonneg h σ
  unfold fullWeight
  positivity

lemma first_sum (h1 : a ≤ 1) (h : RunBound φ K) (N : ℕ) :
    ∑ n ∈ piAntidiag univ N, firstWeight a φ n ≤ K*((1-a)*(Fintype.card ι:ℝ))^N := by
  have e : ∑ n ∈ piAntidiag univ N, firstWeight a φ n =
      (1-a)^N * ∑ f : Fin N → ι, φ (tally f) := by
    rw [← runs_sum,mul_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [firstWeight,(mem_piAntidiag.1 hn).1]
  rw [e]
  refine (mul_le_mul_of_nonneg_left (h N) (pow_nonneg (by linarith) N)).trans_eq ?_
  rw [mul_pow]
  ring

def dropRun : Shape ι → Shape ι
  | (n,[]) => (n,[])
  | (_,p :: t) => (p.2,t)

/-- All shapes of one size. -/
theorem size_sum (h0 : 0 ≤ a) (h1 : a ≤ 1) (hφ : ∀ n, 0 ≤ φ n) (hK : 0 ≤ K)
    (h : RunBound φ K) (m : ℕ) : ∀ F : Finset (Shape ι), (∀ σ ∈ F, shapeSize σ = m) →
      ∑ σ ∈ F, fullWeight a φ σ ≤ K*((Fintype.card ι:ℝ)^m*(1+a*(K-1))^m) := by
  classical
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro F hF
  set c : ℝ := ((Fintype.card ι : ℕ) : ℝ)
  have hc : 0 ≤ c := Nat.cast_nonneg _
  set b := 1+a*(K-1)
  have hb : 0 ≤ b := by
    have : 0 ≤ a*K := mul_nonneg h0 hK
    change 0 ≤ 1+a*(K-1)
    linarith
  have hw := fullWeight_nonneg h0 h1 hφ
  rw [← sum_filter_add_sum_filter_not F fun σ => σ.2 = []]
  have hnil : ∑ σ ∈ F with σ.2 = [], fullWeight a φ σ ≤ K*((1-a)*c)^m := by
    refine le_trans (sum_le_of_cover _ (piAntidiag univ m) (fun n => (n,[])) _ hw
      (fun _ _ h => congrArg Prod.fst h) ?_) ?_
    · rintro ⟨n,t⟩ hσ
      obtain ⟨hσ,rfl : t = []⟩ := mem_filter.1 hσ
      refine ⟨n,mem_piAntidiag.2 ⟨?_,fun _ _ => mem_univ _⟩,rfl⟩
      simpa [shapeSize,stayCount] using hF _ hσ
    · simp only [fullWeight_nil]
      exact first_sum h1 h m
  have hcons : ∑ σ ∈ F with ¬σ.2 = [], fullWeight a φ σ ≤
      ∑ N ∈ range m, K*((1-a)*c)^N*(c*(a*(K*(c^(m-1-N)*b^(m-1-N))))) := by
    rw [← sum_fiberwise_of_maps_to (t:=range m) (g:=fun σ : Shape ι => ∑ i, σ.1 i)]
    · refine sum_le_sum fun N hN => ?_
      have hN := mem_range.1 hN
      let G := (F.image dropRun).filter fun τ => shapeSize τ = m-1-N
      refine le_trans (sum_le_of_cover _ (piAntidiag univ N ×ˢ (univ : Finset ι) ×ˢ G)
        (fun q => (q.1,(q.2.1,q.2.2.1) :: q.2.2.2)) _ hw ?_ ?_) ?_
      · rintro ⟨n,i,n',t⟩ ⟨u,j,u',v⟩ hq
        simp only [Prod.mk.injEq,List.cons.injEq] at hq ⊢
        tauto
      · rintro ⟨n,t⟩ hσ
        obtain ⟨hσ,hn⟩ := mem_filter.1 hσ
        obtain ⟨hσ,ht⟩ := mem_filter.1 hσ
        rcases t with _|⟨⟨i,n'⟩,t⟩
        · exact absurd rfl ht
        have hs := hF _ hσ
        dsimp only at hn
        refine ⟨(n,i,n',t),mem_product.2 ⟨mem_piAntidiag.2 ⟨hn,fun _ _ => mem_univ _⟩,
          mem_product.2 ⟨mem_univ _,mem_filter.2 ⟨mem_image.2 ⟨_,hσ,rfl⟩,?_⟩⟩⟩,rfl⟩
        simp only [shapeSize,stayCount,List.map_cons,List.sum_cons,List.length_cons] at hs ⊢
        omega
      · have hG := ih (m-1-N) (by omega) G fun τ hτ => (mem_filter.1 hτ).2
        simp only [fullWeight_cons,sum_product,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
        rw [← sum_mul]
        refine mul_le_mul (first_sum h1 h N) ?_ ?_ ?_
        · calc _ = c*(a*∑ τ ∈ G, fullWeight a φ τ) := by
                change a*(c*∑ τ ∈ G, fullWeight a φ τ) = _
                ring
            _ ≤ _ := by gcongr
        · exact mul_nonneg h0 (mul_nonneg hc (sum_nonneg fun τ _ => hw τ))
        · exact mul_nonneg hK (pow_nonneg (mul_nonneg (by linarith) hc) N)
    · rintro ⟨n,t⟩ hσ
      obtain ⟨hσ,ht⟩ := mem_filter.1 hσ
      have hs := hF _ hσ
      have hl : 0 < t.length := List.length_pos_iff.2 ht
      simp only [shapeSize,stayCount] at hs
      exact mem_range.2 (by dsimp only; omega)
  refine (add_le_add hnil hcons).trans_eq ?_
  have hg := geom_sum₂_mul (1-a) b m
  have e : ∑ N ∈ range m, K*((1-a)*c)^N*(c*(a*(K*(c^(m-1-N)*b^(m-1-N))))) =
      K*c^m*(a*K)*∑ N ∈ range m, (1-a)^N*b^(m-1-N) := by
    rw [mul_sum]
    refine sum_congr rfl fun N hN => ?_
    have hN := mem_range.1 hN
    have hp : c^m = c^N*c*c^(m-1-N) := by
      rw [← pow_succ,← pow_add]
      congr 1
      omega
    rw [hp,mul_pow]
    ring
  have hb' : 1-a-b = -(a*K) := by
    change 1-a-(1+a*(K-1)) = _
    ring
  rw [hb'] at hg
  rw [e,mul_pow]
  linear_combination -(K*c^m)*hg

end Runs

variable {L : ℕ} [NeZero L] {α : unitInterval} {h : Time} {φ : (ZMod L → ℕ) → ℝ} {K : ℝ}

/-- **The total mass with a product weight.** -/
theorem shape_sum (hφ : ∀ n, 0 ≤ φ n) (hK : 0 ≤ K) (hb : RunBound φ K)
    (F : Finset (Shape (ZMod L))) :
    ∑ σ ∈ F, shapeMass α h σ * runWeight φ σ ≤ K*Real.exp (L*((α:ℝ)*h)*(K-1)) := by
  have h0 : 0 ≤ (α:ℝ) := α.2.1
  have h1 : (α:ℝ) ≤ 1 := α.2.2
  have hh : (0:ℝ) ≤ h := h.2
  set b := 1+(α:ℝ)*(K-1)
  have hb' : 0 ≤ b := by
    have : 0 ≤ (α:ℝ)*K := mul_nonneg h0 hK
    change 0 ≤ 1+(α:ℝ)*(K-1)
    linarith
  have e (σ : Shape (ZMod L)) : shapeMass α h σ * runWeight φ σ =
      Real.exp (-((L:ℝ)*h)) * (h:ℝ)^shapeSize σ / (shapeSize σ).factorial *
        fullWeight α φ σ := by
    unfold shapeMass flatMass fullWeight shapeSize
    ring
  simp only [e]
  rw [← sum_fiberwise_of_maps_to (t:=range (F.sup shapeSize + 1)) (g:=shapeSize)
    (fun σ hσ => mem_range.2 (Nat.lt_succ_of_le (le_sup hσ)))]
  have key : ∀ m ∈ range (F.sup shapeSize + 1), ∑ σ ∈ F with shapeSize σ = m,
      Real.exp (-((L:ℝ)*h)) * (h:ℝ)^shapeSize σ / (shapeSize σ).factorial * fullWeight α φ σ ≤
        Real.exp (-((L:ℝ)*h))*K*(((h:ℝ)*(L*b))^m/m.factorial) := by
    intro m _
    have h₁ : ∑ σ ∈ F with shapeSize σ = m,
        Real.exp (-((L:ℝ)*h)) * (h:ℝ)^shapeSize σ / (shapeSize σ).factorial * fullWeight α φ σ =
        Real.exp (-((L:ℝ)*h)) * (h:ℝ)^m / m.factorial *
          ∑ σ ∈ F with shapeSize σ = m, fullWeight α φ σ := by
      rw [mul_sum]
      exact sum_congr rfl fun σ hσ => by rw [(mem_filter.1 hσ).2]
    have h₂ := size_sum h0 h1 hφ hK hb m (F.filter fun σ => shapeSize σ = m)
      fun σ hσ => (mem_filter.1 hσ).2
    rw [ZMod.card] at h₂
    rw [h₁]
    refine (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans_eq ?_
    rw [mul_pow,mul_pow]
    ring
  refine (sum_le_sum key).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg
    (mul_nonneg hh (mul_nonneg (Nat.cast_nonneg L) hb')) _) (by positivity)).trans_eq ?_
  rw [mul_comm (Real.exp _) K,mul_assoc,← Real.exp_add]
  congr 2
  change -((L:ℝ)*h) + h*(L*(1+(α:ℝ)*(K-1))) = _
  ring

end TetrominoDeposition.Mix
