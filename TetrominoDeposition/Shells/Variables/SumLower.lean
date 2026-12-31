/-
Le Chen. Add deterministic lower estimates on a partition. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Divide
public import TetrominoDeposition.Shells.Variables.Perspective

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {S : Scales} {F : Shape} {V : ℝ → ℝ} {B₀ : ℝ}
  {T γ D M v ε E H w : ℝ} {X : AxisZ} {o : ZeroOption} {a b : Layer}

def LeafLower (F : Shape) (T γ D M v ε E : ℝ) (X : AxisZ) : Prop :=
  ∀ (I : Band) (p : History), p.Valid X none →
    left I ≤ time p.first → time p.last ≤ right I → 0 < p.duration →
    -D ≤ time p.first → time p.last ≤ D → p.duration ≤ T → Box p none M →
    (1-ε) * F.Φ p.duration ((p.finish:ℝ)-p.start) - E * toll T γ p.duration ^ 2 ≤ p.cost v

lemma Box.erase {p : History} (hb : Box p o M) : Box p none M :=
  fun c hc => hb c ⟨layer_all hc.1 o,hc.2⟩

lemma point_lower (f : F.Valid S V B₀) {p : History} (hp : p.Valid X o)
    (he : time p.first = time p.last) (heps : 0 ≤ ε)
    (hE : 2*F.slope + 2 ≤ E * toll T γ 0 ^ 2) (v : ℝ) :
    (1-ε) * F.Φ p.duration ((p.finish:ℝ)-p.start) - E * toll T γ 0 ^ 2 ≤ p.cost v := by
  obtain ⟨hm,hc⟩ := instant hp he v
  rw [History.duration,he,sub_self,f.at_zero]
  have hs := f.slope_pos
  linarith [mul_le_mul_of_nonneg_left hm hs.le, (abs_le.mp hc).1,
    mul_nonneg heps (mul_nonneg hs.le (abs_nonneg ((p.finish:ℝ)-p.start)))]

lemma lower_join (f : F.Valid S V B₀) {c : Layer} {x y z l r el er : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (he : ε ≤ 1)
    (hl : (1-ε) * F.Φ (time b - time a) (y-x) - el ≤ l)
    (hr : (1-ε) * F.Φ (time c - time b) (z-y) - er ≤ r) :
    (1-ε) * F.Φ (time c - time a) (z-x) - (el + er) ≤ l+r := by
  have h := f.subadd (sub_nonneg.mpr (time_mono hab)) (sub_nonneg.mpr (time_mono hbc))
    (y-x) (z-y)
  rw [show time b - time a + (time c - time b) = time c - time a by ring,
    show y - x + (z-y) = z-x by ring] at h
  linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr he)]

lemma leaf_smaller (hg : 0 < γ) (ht : 0 < T) (hE : 0 ≤ E)
    {a b : ℝ} (hab : a ≤ b) :
    E * toll T γ a ^ 2 ≤ E * toll T γ b * toll T γ a := by
  rw [pow_two,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (toll_mono ht hg hab) hE) (by unfold toll; positivity)

theorem sum_lower (f : F.Valid S V B₀) (ht : 0 < T) (hg : 0 < γ)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hE : 0 ≤ E)
    (h0 : 2*F.slope + 2 ≤ E * toll T γ 0 ^ 2)
    (hc : Cutting X) (low : LeafLower F T γ D M v ε E X)
    (part : Partition T γ o a b w)
    (ha : -D ≤ time a) (hb : time b ≤ D) (hd : time b - time a ≤ H) (hh : H ≤ T)
    {p : History} {x y : ℤ} (hp : Endpoints X o a b x y p) (hm : Box p o M) :
    (1-ε) * F.Φ (time b - time a) ((y:ℝ)-x) - E * toll T γ H * w ≤ p.cost v := by
  induction part generalizing p x y with
  | point _ _ _ ht' =>
    rcases hp with ⟨⟨hp,rfl,rfl⟩,rfl,rfl⟩
    have hh' : 0 ≤ H := by linarith
    exact (sub_le_sub_left (leaf_smaller hg ht hE hh') _).trans (point_lower f hp ht' he h0 v)
  | piece I _ _ passive lt l r =>
    rcases hp with ⟨⟨hp,rfl,rfl⟩,rfl,rfl⟩
    exact (sub_le_sub_left (leaf_smaller hg ht hE hd) _).trans
      (low I p (passive.change hp none) l r (sub_pos.mpr lt) ha hb (hd.trans hh) hm.erase)
  | @cut a b c u w l r il ir =>
    rcases hp with ⟨⟨hp,rfl,rfl⟩,rfl,rfl⟩
    have h1 := on_first hp
    have h2 := on_last hp
    have hm' : p.On o b := ⟨l.bounds.2.1,l.bounds.2.2,r.bounds.2.2⟩
    have hl := time_mono hm'.2.1
    have hr := time_mono hm'.2.2
    have ls := il ha (hr.trans hb) (by linarith)
      (cut_endpoints hc hp h1 hm' hm'.2.1) (cut_box hc hp h1 hm' hm)
    have rs := ir (ha.trans hl) hb (by linarith)
      (cut_endpoints hc hp hm' h2 hm'.2.2) (cut_box hc hp hm' h2 hm)
    rw [at_first hp] at ls
    rw [mul_add,cost_split hc hp hm' v]
    exact lower_join f hm'.2.1 hm'.2.2 he' ls rs

end TetrominoDeposition.Shells.Variables
