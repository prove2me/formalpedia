-- Prove2me | Theorems.hex_fe.hex_2e.Thm_growth_function_le_sauer_shelah
-- name    : growth_function_le_sauer_shelah
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T05:36:20.532176+00:00
-- url     : https://prove2.me/theorems/fe2ef9c3-3c97-48e4-a993-c7ea9ac130f6
-- title:
--   growth function le sauer shelah: growth function le sauer shelah
-- statement:
--   The growth function le sauer shelah construction uses the growth function le sauer shelah property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/FormalLearningTheory/Bridge.lean#L463-L481
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/FormalLearningTheory/Bridge.lean#L463-L481

module
public import Definitions.hex_e3.hex_be.Def_LeanPool_FormalLearningTheory_Data
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Definitions.hex_10.hex_28.Def_LeanPool_FormalLearningTheory_Complexity_Ordinal
public import Definitions.hex_de.hex_0b.Def_LeanPool_FormalLearningTheory_Complexity_Structures
public import Definitions.hex_c2.hex_78.Def_LeanPool_FormalLearningTheory_Learner_Bayesian
public import Definitions.hex_84.hex_e7.Def_LeanPool_FormalLearningTheory_Complexity_Generalization_Core
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Definitions.hex_9c.hex_04.Def_LeanPool_FormalLearningTheory_Bridge
set_option autoImplicit true
@[expose] public section
public section
universe u v

theorem growth_function_le_sauer_shelah {X : Type u} [Fintype X] [DecidableEq X]
    (C : Finset (X → Bool)) (d : ℕ)
    (hd : Finset.vcDim (conceptClassToFinsetFamily C) = d) (m : ℕ) (_hm : d ≤ m) :
    GrowthFunction X (↑C : Set (X → Bool)) m ≤
      ∑ i ∈ Finset.range (d + 1), Nat.choose m i := by sorry
