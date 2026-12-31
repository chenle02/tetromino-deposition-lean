/- Le Chen. X1b. A finite set of sites valid at every cut and price. -/
module

public import TetrominoDeposition.Sh.VacancyLaws.Silent
public import TetrominoDeposition.Sh.VacancyTarget
public import TetrominoDeposition.Shells.Interior.CertFinite
public import TetrominoDeposition.Exchange.PriceIdentity.KBot

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

open CuttingPlanarity
namespace Quiet

variable {n : Counts} {a c d e : Layer} {p : History} {A B : Sources} {T : Time} {i : ℤ}

/-- All sites visited by any whole history from the list, with no restriction on optimality. -/
def sites (n : Counts) (T : Time) (A : Sources) : Set ℤ :=
  ⋃ p ∈ {p | path n (pre T) (post 0) p ∧ ∃ v, fromList A p v}, range p.site

lemma sites_finite (hn : good n) (T : Time) (A : Sources) : (sites n T A).Finite :=
  (offered_finite hn A _ _).biUnion fun p _ => Interior.cert_sites_finite p

lemma prefix_site (hn : good n) (hc : IsLayer none c) (he : c ≤ post 0)
    (hp : path n (pre T) c p) {v : ℝ} (hv : fromList A p v) :
    p.finish ∈ sites n T A := by
  obtain ⟨q,hq,hs⟩ := path_exists hn ⟨hc,post_layer _ _,he,le_rfl⟩ p.finish
  obtain ⟨h,_,hl,_⟩ := glue hp hq hs.symm
  obtain ⟨j,hj,_⟩ := hv
  unfold sites
  refine mem_iUnion₂.mpr ⟨p.join q,⟨h,_,j,hj,rfl⟩,c,?_⟩
  exact (hl c le_rfl).trans (congrArg p.site hp.2.2.symm)

lemma live_subset (hn : good n) (hc : IsLayer none c) (he : c ≤ post 0) (T : Time)
    (A : Sources) : live (arrival n A (pre T) c) ⊆ sites n T A := by
  intro i hi
  rcases arrival_best hn A (pre T) c i with ⟨_,e⟩|⟨v,hv,_⟩
  · exact (hi e).elim
  obtain ⟨p,hp,hs,rfl⟩ := hv.1
  exact prefix_site hn hc he hp hs

def watch (n : Counts) (T : Time) (A B : Sources) : Set ℤ :=
  let J := sites n T A ∪ sites n T B
  J ∪ (fun i => i-1) '' J

lemma watch_finite (hn : good n) (T : Time) (A B : Sources) :
    (watch n T A B).Finite := by
  have h := (sites_finite hn T A).union (sites_finite hn T B)
  exact h.union (h.image _)

lemma hat_subset (hn : good n) (hc : IsLayer none c) (he : c ≤ post 0)
    (T : Time) (A B : Sources) (b : ℝ) :
    live (hat (rows n T A B c) b) ⊆ watch n T A B := by
  apply Exchange.PriceIdentity.shiftArr_support_subset
  intro i hi
  have hi' : i ∈ live (arrival n A (pre T) c) ∪ live (arrival n B (pre T) c) := by
    simp [combined,rows] at hi
    simp [live]; tauto
  exact union_subset_union (live_subset hn hc he T A) (live_subset hn hc he T B) hi'

lemma steady (hn : good n) (ht : pre T ≤ c) (hcd : Span c d)
    (hq : ∀ i ∈ watch n T A B, idle n c d i) (b : ℝ) :
    base (rows n T A B c) b = base (rows n T A B d) b := by
  have ea := arrival_eq (A := A) hn ht hcd fun _ hp _ hv =>
    hq _ (.inl (.inl (prefix_site hn hcd.1 (hcd.2.2.1.trans hcd.2.2.2) hp hv)))
  have eb := arrival_eq (A := B) hn ht hcd fun _ hp _ hv =>
    hq _ (.inl (.inr (prefix_site hn hcd.1 (hcd.2.2.1.trans hcd.2.2.2) hp hv)))
  have eq : hat (rows n T A B d) b = hat (rows n T A B c) b := by
    unfold rows
    rw [← ea,← eb]
    rfl
  unfold base
  rw [eq]
  have ec (i : ℤ) : hat (rows n T A B c) b i + (rows n T A B c).H i =
      hat (rows n T A B c) b i + (rows n T A B d).H i := by
    by_cases h : hat (rows n T A B c) b i = ⊥
    · simp [h]
    exact congrArg (_ + ·) (cont_eq hn hcd hcd.2.2.2
      (hq i (hat_subset hn hcd.1 (hcd.2.2.1.trans hcd.2.2.2) T A B b h)))
  unfold value
  rw [funext ec]

variable {s t u : Time}

lemma instant_eq (hn : good n) (ht : t ≤ T)
    (hq : ∀ i ∈ watch n T A B, ¬ring n i t) (b : ℝ) :
    base (rows n T A B (pre t)) b = base (rows n T A B (post t)) b := by
  refine steady hn (span_pre ht).2.2.1 (span_instant t) ?_ b
  intro i hi v h₁ h₂
  obtain rfl := one_time h₁ h₂
  exact hq i hi

private lemma before_lt (h : post s ≤ pre t) : t < s := by
  have h' : -(s:ℝ) ≤ -(t:ℝ) := Prod.Lex.monotone_fst _ _ h
  refine lt_of_le_of_ne (NNReal.coe_le_coe.mp (neg_le_neg_iff.mp h')) ?_
  rintro rfl
  exact (pre_lt_post _).not_ge h

/-- Both endpoint events, if present, lie outside this open strip of time. -/
lemma gap_eq (hn : good n) (hst : s < t) (ht : t ≤ T)
    (hq : ∀ i ∈ watch n T A B, ∀ u ∈ Ioo s t, ¬ring n i u) (b : ℝ) :
    base (rows n T A B (post t)) b = base (rows n T A B (pre s)) b := by
  have h : post t ≤ pre s :=
    Prod.Lex.toLex_le_toLex.mpr (.inl (neg_lt_neg (show (s:ℝ) < t by exact_mod_cast hst)))
  have hs : Span (post t) (pre s) :=
    ⟨post_layer _ _,pre_layer _ _,h,(pre_le_post s).trans (post_zero s)⟩
  refine steady hn ((span_pre ht).2.2.1.trans (pre_le_post _)) hs ?_ b
  exact fun i hi u h₁ h₂ => hq i hi u ⟨before_lt h₂,before_lt h₁⟩

end Quiet

end TetrominoDeposition.Sh.Vacancy
