/-
Le Chen. Total counts from a marked record and the pathwise inverse marking. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Support

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (RecordZ Tag Bits)
open Graphical (Counts Time regular)

def channel (x : RecordZ) (i : ℤ) (e : Bool) (t : Time) := (x (i,e) t).toNat

def total (x : RecordZ) : Counts :=
  fun i t => channel x i true t + channel x i false t

def recolour (x : RecordZ) : Bits := fun p =>
  nextBit (channel x p.1 true) (channel x p.1 false) p.2

lemma total_meas : Measurable total := by
  unfold total channel
  refine Measurable.of_eval fun i => Measurable.of_eval fun t => Measurable.add ?_ ?_
  all_goals
    exact (measurable_of_countable Int.toNat).comp
      ((measurable_pi_apply _).comp (measurable_pi_apply _))

lemma total_store (n : Counts) (b : Bits) : total (Cell.storeField (Cell.fieldOf n b)) = n := by
  funext i t
  simp only [total, channel, Cell.storeField, Cell.fieldOf, Int.toNat_natCast]
  exact Cell.split_sum (fun k => b (i,k)) 0 (n i t)

variable {x : RecordZ}

lemma channel_mono (h : Trace x) (i : ℤ) (e : Bool) : Monotone (channel x i e) :=
  fun _ _ hst => Int.toNat_le_toNat ((h (i,e)).2.1 hst)

lemma total_path (h : Trace x) (i : ℤ) :
    total x i 0 = 0 ∧ Monotone (total x i) ∧ IsCadlag (total x i) := by
  have hm : Monotone (total x i) :=
    fun _ _ hst => Nat.add_le_add (channel_mono h i true hst) (channel_mono h i false hst)
  refine ⟨by simp [total,channel,fun p => (h p).1],hm,fun t => ?_,
    fun t => ⟨_,hm.tendsto_leftLim t⟩⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [(h (i,true)).2.2 t, (h (i,false)).2.2 t] with s ha hb
  simp only [total,channel,ha,hb]

lemma stream_decode (h : Trace x) (i : ℤ) (t : Time) (e : Bool) :
    Cell.stream e (total x) (recolour x) i t = channel x i e t := by
  have ha : Cell.stream true (total x) (recolour x) i t = channel x i true t :=
    (tally_rank (channel x i true) (channel x i false) _).trans
      (prefix_at _ _ (channel_mono h i true) (channel_mono h i false) t)
  cases e
  · have hb : Cell.stream true (total x) (recolour x) i t +
        Cell.stream false (total x) (recolour x) i t = total x i t :=
      Cell.split_sum (fun k => recolour x (i,k)) 0 (total x i t)
    rw [ha] at hb
    exact Nat.add_left_cancel hb
  · exact ha

lemma restore (h : Trace x) : x = Cell.storeField (Cell.fieldOf (total x) (recolour x)) := by
  funext p t
  have h₀ : 0 ≤ x p t := (h p).1.ge.trans ((h p).2.1 zero_le)
  exact (Int.toNat_of_nonneg h₀).symm.trans (congrArg (fun n : ℕ => (n:ℤ))
    (stream_decode h p.1 t p.2).symm)

end TetrominoDeposition.Shells.Variables
