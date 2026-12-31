/-
Le Chen. Cutting a ring path where it first moves a fixed distance, and adding the pieces.
Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.FourCover.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

namespace TetrominoDeposition.Ring.FourCover

open Graphical Confined Box Lift Returns

section Paths

variable {M : ℕ}

lemma slice_mid {α : Type*} (X : List α) {i₀ i j : ℕ} (h0 : i₀ ≤ i) (hij : i ≤ j)
    (hj : j ≤ X.length) :
    X.drop i₀ = (X.take i).drop i₀ ++ (X.take j).drop i ++ X.drop j := by
  have e1 : X.drop i₀ = (X.take j).drop i₀ ++ X.drop j := by
    conv_lhs => rw [← List.take_append_drop j X]
    rw [List.drop_append_of_le_length (by simp; omega)]
  have e2 : (X.take j).drop i₀ = ((X.take j).take i).drop i₀ ++ (X.take j).drop i := by
    conv_lhs => rw [← List.take_append_drop i (X.take j)]
    rw [List.drop_append_of_le_length (by simp; omega)]
  rw [e1,e2,List.take_take,Nat.min_eq_left hij]

lemma walk_end {ws : List (Letter M)} {x : ℤ} {zs : List ℤ} {y q : ℤ}
    (h : Walk ws x zs y q) : y ∈ x :: zs := by
  induction ws generalizing x zs q with
  | nil =>
    rw [Walk] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    simp
  | cons a ws ih =>
    rw [Walk] at h
    obtain ⟨z,r,v,rfl,_,hw⟩ := h
    exact List.mem_cons_of_mem _ (ih hw)

lemma trace_end {S : List (Letter M)} {x y q : ℤ} {V : Set ℤ} (h : traceRing S x y q V) :
    y ∈ V := by
  obtain ⟨zs,hw,rfl⟩ := h
  exact walk_end hw

/-- The later part is read first, from x to z; then the earlier part. -/
lemma trace_concat {u w : List (Letter M)} {x z y d a : ℤ} {U W : Set ℤ}
    (hw : traceRing w x z d U) (hu : traceRing u z y a W) :
    traceRing (u ++ w) x y (a + d) (U ∪ W) := by
  obtain ⟨l,hl,rfl⟩ := hw
  obtain ⟨e,he,rfl⟩ := hu
  refine ⟨l ++ e,?_,?_⟩
  · rw [List.reverse_append,walk_append_iff]
    exact ⟨z,l,e,a,d,hl,he,rfl,rfl⟩
  · have hz := walk_end hl
    rw [List.mem_cons] at hz
    ext p
    simp only [seen,mem_union,mem_ofPred_eq,List.mem_cons,List.mem_append]
    constructor
    · rintro ((h|h)|(h|h))
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · subst h
        rcases hz with h|h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rintro (h|h|h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)

/-- Stays at both ends extend a path to a larger slice without loss. -/
lemma pad_trace {S : List (Letter M)} {x y q : ℤ} {V : Set ℤ} (h : traceRing S x y q V)
    (A C : List (Letter M)) : ∃ p, q ≤ p ∧ traceRing (A ++ S ++ C) x y p V := by
  obtain ⟨c,hc,hC⟩ := word_stays C x
  obtain ⟨a,ha,hA⟩ := word_stays A y
  have h2 := trace_concat (trace_concat hC h) hA
  rw [singleton_union,insert_eq_of_mem h.mem,union_singleton,insert_eq_of_mem (trace_end h)]
    at h2
  exact ⟨a + (q + c),by omega,by rwa [List.append_assoc]⟩

lemma edge_dist {a : Letter M} {x z r : ℤ} (h : Edge a x z r) : |z - x| ≤ 4 := by
  rcases h with ⟨j,hj,_,c,hc,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
  · have := ((step_bounds a.2 j hj).2.2 c hc).1
    rwa [show x - j + c - x = c - j by ring]
  · simp

/-- Split at the first letter after which the path is at distance R
from o. The later piece stays within R + 4 of o. -/
lemma first_exit (o R : ℤ) (S : List (Letter M)) :
    ∀ {x y q : ℤ} {V : Set ℤ}, traceRing S x y q V → |x - o| < R →
      (∃ l ∈ V, R ≤ |l - o|) →
      ∃ (k : ℕ) (u q₁ q₂ : ℤ) (V₁ V₂ : Set ℤ), k < S.length ∧
        traceRing (S.drop k) x u q₂ V₂ ∧ traceRing (S.take k) u y q₁ V₁ ∧
        R ≤ |u - o| ∧ (∀ l ∈ V₂, |l - o| ≤ R + 4) ∧ q = q₁ + q₂ ∧ V = V₂ ∪ V₁ := by
  induction S using List.reverseRecOn with
  | nil =>
    intro x y q V h hx hl
    obtain ⟨l,hl,hR⟩ := hl
    obtain ⟨_,_,rfl⟩ := trace_nil.mp h
    rw [mem_singleton_iff] at hl
    subst hl
    omega
  | append_singleton S a ih =>
    intro x y q V h hx hl
    obtain ⟨z,r,U,he,ht,rfl⟩ := (trace_append a).mp h
    have hzx := edge_dist he
    have hzo : |z - o| ≤ |z - x| + |x - o| := abs_sub_le z x o
    by_cases hz : R ≤ |z - o|
    · have h1 : traceRing ([] ++ [a]) x z r (insert x {z}) :=
        (trace_append a).mpr ⟨z,r,{z},he,trace_nil.mpr ⟨rfl,sub_self r,rfl⟩,rfl⟩
      rw [List.nil_append] at h1
      refine ⟨S.length,z,q-r,r,U,insert x {z},by simp,?_,?_,hz,?_,by ring,?_⟩
      · rwa [List.drop_left]
      · rwa [List.take_left]
      · intro l hl
        rcases hl with rfl | hl
        · omega
        · rw [mem_singleton_iff] at hl
          subst hl
          omega
      · rw [insert_union,singleton_union,insert_eq_of_mem ht.mem]
    · push Not at hz
      have hl' : ∃ l ∈ U, R ≤ |l - o| := by
        obtain ⟨l,hl,hR⟩ := hl
        rcases hl with rfl | hl
        · omega
        · exact ⟨l,hl,hR⟩
      obtain ⟨k,u,q₁,q₂,V₁,V₂,hk,hd,htk,hu,hpos,hq,hV⟩ := ih ht hz hl'
      refine ⟨k,u,q₁,q₂ + r,V₁,insert x V₂,by simp; omega,?_,?_,hu,?_,by omega,?_⟩
      · rw [List.drop_append_of_le_length hk.le]
        exact (trace_append a).mpr ⟨z,r,V₂,he,by rwa [add_sub_cancel_right],rfl⟩
      · rwa [List.take_append_of_le_length hk.le]
      · intro l hl
        rcases hl with rfl | hl
        · omega
        · exact hpos l hl
      · rw [hV,insert_union]

end Paths

/-- Every index between two cuts is itself a cut at some intermediate time. -/
lemma cut_exists {L : ℕ} [NeZero L] {n : Counts} (hn : regular n) (m : Cell.Bits)
    {a b : Time} {i j k : ℕ} (hab : a ≤ b)
    (hi : cut (fun T => doubled (word L n m T)) a i)
    (hj : cut (fun T => doubled (word L n m T)) b j) (hik : i ≤ k) (hkj : k ≤ j) :
    ∃ τ, a ≤ τ ∧ τ ≤ b ∧ cut (fun T => doubled (word L n m T)) τ k := by
  set w := fun T => doubled (word L n m T)
  have mono : ∀ r r' : Time, r ≤ r' → (w r).length ≤ (w r').length :=
    fun r r' h => (prefix_double (prefix_word L hn m) r r' h).length_le
  set S := {τ : Time | k ≤ (w τ).length}
  have hbS : b ∈ S := hkj.trans hj.1
  have hne : S.Nonempty := ⟨b,hbS⟩
  set τ₀ := sInf S
  have hτb : τ₀ ≤ b := csInf_le (OrderBot.bddBelow S) hbS
  have hev : ∀ᶠ r in 𝓝[>] τ₀, total (sites L n) r = total (sites L n) τ₀ := by
    have h1 : ∀ i : ZMod L, ∀ᶠ r in 𝓝[>] τ₀, n i.val r = n i.val τ₀ := by
      intro i
      have hc : ContinuousWithinAt (n i.val) (Ioi τ₀) τ₀ :=
        (hn i.val).2.2.1.isRightContinuous τ₀
      rw [ContinuousWithinAt,nhds_discrete,tendsto_pure] at hc
      exact hc
    filter_upwards [Filter.eventually_all.mpr h1] with r hr
    exact Finset.sum_congr rfl fun i _ => hr i
  have key : k ≤ (w τ₀).length := by
    by_contra hlt
    obtain ⟨c,hc,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
    obtain ⟨r,hr,hrc⟩ := exists_lt_of_csInf_lt hne hc
    have hτr : τ₀ ≤ r := csInf_le (OrderBot.bddBelow S) hr
    rcases eq_or_lt_of_le hτr with he | he
    · exact hlt (he ▸ hr)
    · have htot : total (sites L n) r = total (sites L n) τ₀ := hsub ⟨he,hrc⟩
      have hw : w r = w τ₀ := by simp only [w,word,htot]
      exact hlt (hw ▸ hr)
  refine ⟨max a τ₀,le_max_left _ _,max_le hab hτb,
    key.trans (mono _ _ (le_max_right _ _)),?_⟩
  intro r hr
  rcases lt_max_iff.mp hr with h | h
  · exact (hi.2 r h).trans hik
  · have : r ∉ S := notMem_of_lt_csInf h (OrderBot.bddBelow S)
    exact (lt_of_not_ge this).le

section Pieces

variable {M : ℕ}

/-- A window bound on enclosing words gives the bound between two cuts.
The left time is approached from below, which also covers twin cuts. -/
lemma window_cut (w : Time → List (Letter M)) (s t : Time) {v d E : ℝ} (hv : 0 ≤ v)
    (Pv : Set ℤ → Prop)
    (hwin : ∀ a' b : Time, s ≤ a' → a' ≤ b → b ≤ t → ∀ (x y q : ℤ) (V : Set ℤ), Pv V →
      traceRing ((w b).drop (w a').length) x y q V → bound v d E a' b x y q)
    {a b : Time} {i j : ℕ} (hs : s ≤ a) (hab : a ≤ b) (hb : b ≤ t) (hsi : (w s).length ≤ i)
    (hij : i ≤ j) (hi : cut w a i) (hj : cut w b j) {x y q : ℤ} {V : Set ℤ} (hV : Pv V)
    (h : traceRing (((w b).take j).drop i) x y q V) : bound v d E a b x y q := by
  have key : ∀ a' : Time, s ≤ a' → a' ≤ a → (w a').length ≤ i →
      (q:ℝ) - v * ((b:ℝ) - a') ≤ E - d * |(x:ℝ) - y| := by
    intro a' hs' ha' hl
    have hsl := slice_mid (w b) hl hij hj.1
    obtain ⟨p,hqp,hpath⟩ := pad_trace h (((w b).take i).drop (w a').length) ((w b).drop j)
    rw [← hsl] at hpath
    have hw := hwin a' b hs' (ha'.trans hab) hb x y p V hV hpath
    unfold bound at hw
    have : (q:ℝ) ≤ p := Int.cast_le.mpr hqp
    linarith
  unfold bound
  rcases eq_or_lt_of_le hs with heq | hlt
  · subst heq
    exact key s le_rfl le_rfl hsi
  · apply le_of_forall_pos_le_add
    intro ε hε
    let e : Time := ⟨ε / (v + 1),by positivity⟩
    have he : 0 < e := by
      change (0:ℝ) < ε / (v + 1)
      positivity
    have hcoe : ((e : Time) : ℝ) = ε / (v + 1) := rfl
    let a' := max s (a - e)
    have ha'a : a' < a := max_lt hlt (tsub_lt_self (bot_le.trans_lt hlt) he)
    have k := key a' (le_max_left _ _) ha'a.le (hi.2 a' ha'a)
    have h1 : a ≤ (a - e) + e := le_tsub_add
    have h2 : (a - e) ≤ a' := le_max_right _ _
    have h1' : (a:ℝ) ≤ ((a - e : Time):ℝ) + (e:ℝ) := by exact_mod_cast h1
    have h2' : ((a - e : Time):ℝ) ≤ a' := by exact_mod_cast h2
    have hgap : (a:ℝ) - a' ≤ ε / (v + 1) := by linarith
    have hve : v * (ε / (v + 1)) ≤ ε := by
      rw [mul_div_assoc',div_le_iff₀ (by positivity)]
      nlinarith
    have := mul_le_mul_of_nonneg_left hgap hv
    linarith

/-- Cut at the first move by R from the previous cut. A completed piece
pays (M+δ)B beyond its displacement charge; adding the pieces gives
the bound between cuts and, after an exit, the shortfall δB. -/
lemma cut_bounds (w : Time → List (Letter M)) (s t : Time) {v β Mc δ : ℝ} {R : ℤ}
    (hβ : 0 < β) (hM : 0 ≤ Mc) (hδ : 0 ≤ δ) (hR : 1 ≤ R)
    (hRβ : 4 * (2*Mc + δ) * β^2 ≤ R)
    (hp : ∀ a b, a ≤ b → w a <+: w b)
    (hce : ∀ (a b : Time) (i j k : ℕ), a ≤ b → cut w a i → cut w b j → i ≤ k → k ≤ j →
      ∃ τ, a ≤ τ ∧ τ ≤ b ∧ cut w τ k)
    (hpiece : ∀ (a b : Time) (i j : ℕ), s ≤ a → a ≤ b → b ≤ t → (w s).length ≤ i → i ≤ j →
      cut w a i → cut w b j → ∀ (x y q : ℤ) (V : Set ℤ), (∀ l ∈ V, |l - x| ≤ R + 4) →
      traceRing (((w b).take j).drop i) x y q V → bound v (1/(2*β)) (Mc*β) a b x y q) :
    ∀ (N : ℕ) (a b : Time) (i j : ℕ), j - i ≤ N → s ≤ a → a ≤ b → b ≤ t →
      (w s).length ≤ i → i ≤ j → cut w a i → cut w b j →
      ∀ (x y q : ℤ) (V : Set ℤ), traceRing (((w b).take j).drop i) x y q V →
      bound v (1/(4*β)) (Mc*β) a b x y q ∧
      ((∃ l ∈ V, R ≤ |l - x|) →
        (q:ℝ) - v * ((b:ℝ) - a) ≤ -(δ*β) - (1/(4*β)) * |(x:ℝ) - y|) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro a b i j hN hs hab hb hsi hij hi hj x y q V h
  set c := 1/(4*β) with hcdef
  have hc0 : 0 < c := by positivity
  have hc2 : 1/(2*β) = 2 * c := by rw [hcdef]; field_simp; ring
  by_cases hex : ∃ l ∈ V, R ≤ |l - x|
  · obtain ⟨k₀,u,q₁,q₂,V₁,V₂,hk,h₂,h₁,hu,hpos,hq,hV⟩ :=
      first_exit x R _ h (by simp; omega) hex
    have hlen : (((w b).take j).drop i).length = j - i := by
      simp only [List.length_drop,List.length_take]
      rw [Nat.min_eq_left hj.1]
    rw [hlen] at hk
    set k := i + k₀ with hkdef
    have hik : i ≤ k := Nat.le_add_right _ _
    have hkj : k ≤ j := by omega
    obtain ⟨τ,haτ,hτb,hτ⟩ := hce a b i j k hab hi hj hik hkj
    have e₂ : (((w b).take j).drop i).drop k₀ = ((w b).take j).drop k := by
      rw [List.drop_drop]
    have hpre : (w τ).take k = (w b).take k := by
      obtain ⟨tl,htl⟩ := hp τ b hτb
      rw [← htl,List.take_append_of_le_length hτ.1]
    have e₁ : (((w b).take j).drop i).take k₀ = ((w τ).take k).drop i := by
      rw [hpre,List.take_drop,List.take_take,Nat.min_eq_left (by omega)]
    rw [e₂] at h₂
    rw [e₁] at h₁
    have B2 := hpiece τ b k j (hs.trans haτ) hτb hb (hsi.trans hik) hkj hτ hj x u q₂ V₂
      hpos h₂
    have B1 := (ih (k - i) (by omega) a τ i k le_rfl hs haτ (hτb.trans hb) hsi hik hi hτ
      u y q₁ V₁ h₁).1
    unfold bound at B1 B2
    rw [hc2] at B2
    have hRu : (R:ℝ) ≤ |(x:ℝ) - u| := by
      rw [abs_sub_comm]
      exact_mod_cast hu
    have cR : (2*Mc + δ) * β ≤ c * R := by
      rw [hcdef,div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
      nlinarith
    have cRu : c * R ≤ c * |(x:ℝ) - u| := mul_le_mul_of_nonneg_left hRu hc0.le
    have tri : c * |(x:ℝ) - y| ≤ c * |(x:ℝ) - u| + c * |(u:ℝ) - y| := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) hc0.le
    have hqr : (q:ℝ) = q₁ + q₂ := by rw [hq]; push_cast; ring
    have hδβ : 0 ≤ δ * β := mul_nonneg hδ hβ.le
    have hMβ : 0 ≤ Mc * β := mul_nonneg hM hβ.le
    have goal2 : (q:ℝ) - v * ((b:ℝ) - a) ≤ -(δ*β) - c * |(x:ℝ) - y| := by
      rw [hqr]
      nlinarith
    refine ⟨?_,fun _ => goal2⟩
    unfold bound
    linarith
  · push Not at hex
    have hb2 := hpiece a b i j hs hab hb hsi hij hi hj x y q V
      (fun l hl => (hex l hl).le.trans (by omega)) h
    refine ⟨?_,fun ⟨l,hl,hR'⟩ => absurd (hex l hl) (not_lt.mpr hR')⟩
    unfold bound at hb2 ⊢
    rw [hc2] at hb2
    have : 0 ≤ c * |(x:ℝ) - y| := mul_nonneg hc0.le (abs_nonneg _)
    linarith

end Pieces

end TetrominoDeposition.Ring.FourCover
