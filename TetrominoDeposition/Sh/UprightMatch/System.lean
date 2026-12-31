/-
Le Chen. T:sh-order, I14b, I14c. One system of the bar with its best
values attained, and the tests of R4 on it.
The bar form of Exchange/OptionsStays and Exchange/OptionsManyTarget.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Arrivals
public import TetrominoDeposition.Sh.UprightPositiveCutsProofTransfer
public import TetrominoDeposition.Exchange.OptionsStays
public import TetrominoDeposition.Exchange.OptionsManyTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Shells Shells.Variables Exchange Exchange.System

universe u

variable {s : System} {J : Bool} {o : ZeroOption} {p : History} {c : ℝ}

/-- An admissible system whose best values, arrivals and continuations are attained. -/
structure Able (s : System) : Prop extends Windows.Admissible s where
  top : ∀ J, IsGreatest {a | ∃ p c, s.Runs none J p c ∧ a = c + pay p} (Windows.best s J)
  entry : ∀ a, IsLayer none a → before (-s.cut.1) ≤ a → a ≤ before s.rest →
    ∀ J i, Best (Windows.arrivals s a J i) (arrival s a J i)
  leave : ∀ b, IsLayer none b → before (-s.cut.1) ≤ b → b ≤ before s.rest →
    ∀ i, Best (Windows.continuations s b i) (exit s b i)

lemma idle_run : s.Runs (some (none,false)) J p c ↔ s.Runs none J p c :=
  and_congr Exchange.Windows.idle_iff Iff.rfl

theorem able (paths : UprightPaths.{u}) (hs : Windows.Admissible s) : Able s := by
  refine ⟨hs,fun J => ⟨?_,?_⟩,fun a la h1 h2 => arrival_best paths hs la h1 h2,
    fun b lb h1 h2 => exit_best paths hs lb h1 h2⟩
  · obtain ⟨p,c,h,e⟩ := Windows.idle_attained paths hs J
    exact ⟨p,c,idle_run.mp h,e⟩
  · rintro a ⟨p,c,h,rfl⟩
    exact Windows.idle_le paths hs (idle_run.mpr h)

lemma rest_pos (hA : Able s) : 0 < s.rest := sub_pos.mpr hA.time.2

lemma hor_pos (hA : Able s) : 0 < s.hor := hA.time.1.trans hA.time.2

/-- No ordinary path of a class exceeds the best value of the class. -/
theorem runs_best (hA : Able s) (h : s.Runs none J p c) : c + pay p ≤ Windows.best s J :=
  (hA.top J).2 ⟨p,c,h,rfl⟩

lemma score_iff {a : ℝ} :
    scored (Free (fun k => (s.offers J).site k - s.cut.2) (s.offers J).offer) p a ↔
      ∃ k, (s.offers J).site k = p.start + s.cut.2 ∧ a = (s.offers J).offer k + pay p := by
  change scored (Free ({s.offers J with
    site := fun k => (s.offers J).site k - s.cut.2} : Ordered.Offers).site
    ({s.offers J with
      site := fun k => (s.offers J).site k - s.cut.2} : Ordered.Offers).offer) p a ↔ _
  rw [Refill.First.paid]
  exact exists_congr fun k => and_congr
    ⟨fun h => (eq_sub_iff_add_eq.mp h).symm,fun h => eq_sub_iff_add_eq.mpr h.symm⟩ Iff.rfl

/-- An option path of slack at most B competes with the ordinary paths. -/
lemma competes (hA : Able s) (hr : s.Runs o J p c) {B : ℝ}
    (hs : Windows.best s J - B ≤ c + pay p) :
    Swaps.Competes s.axis o (Free (fun k => (s.offers J).site k - s.cut.2)
      (s.offers J).offer) B p := by
  obtain ⟨hp,k,hk,rfl⟩ := runs_offer.mp hr
  refine ⟨hp.1,Windows.best s J,_,?_,score_iff.mpr ⟨k,hk,rfl⟩,hs⟩
  rw [hp.2.1,hp.2.2,Refill.First.ordinary_before,Refill.First.ordinary_before]
  constructor
  · obtain ⟨q,g,hq,he⟩ := (hA.top J).1
    obtain ⟨hv,j,hj,rfl⟩ := runs_offer.mp hq
    exact ⟨q,hv,score_iff.mpr ⟨j,hj,he⟩⟩
  · rintro a ⟨q,hq,ha⟩
    obtain ⟨j,hj,rfl⟩ := score_iff.mp ha
    exact runs_best hA (runs_offer.mpr ⟨hq,j,hj,rfl⟩)

/-- An ordinary path of the class J, of slack at most e, within K of the cut
at every layer up to time distance T. -/
def Tame (s : System) (J : Bool) (e T K : ℝ) (p : History) : Prop :=
  ∃ c : ℝ, s.Runs none J p c ∧ Windows.best s J - e ≤ c + pay p ∧
    ∀ a, p.On none a → |time a| ≤ T → |(p.site a : ℝ)| ≤ K

/-- The two tests of R4 about the cut. -/
def MeetsMany (s : System) (r W b D₀ ξ ξ' w₀ : ℝ) : Prop :=
  ∀ (J : Bool) (p q : History),
    (Tame s J (ξ*b) (8*r) (D₀*W) p → Tame s J (ξ*b) (8*r) (D₀*W) q →
      Interior.MeetIn (-(4*r)) (8*r) (r/16) p q) ∧
    (Tame s J (ξ'*b) (8*r) (D₀*W) p → Tame s J (ξ'*b) (8*r) (D₀*W) q →
      ∀ a, p.On none a → q.On none a → time a = 0 →
        |(p.site a : ℝ) - q.site a| ≤ w₀*W/10)

end TetrominoDeposition.Sh.Upright.MatchPort
