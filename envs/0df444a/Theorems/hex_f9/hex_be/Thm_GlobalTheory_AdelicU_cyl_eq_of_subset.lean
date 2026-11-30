-- Prove2me | Theorems.hex_f9.hex_be.Thm_GlobalTheory_AdelicU_cyl_eq_of_subset
-- name    : GlobalTheory.AdelicU.cyl_eq_of_subset
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:07:08.745631+00:00
-- url     : https://prove2.me/theorems/f9bed29a-8469-5d87-ad18-38b0d6c3c38b
-- title:
--   Adelic U: cyl eq of subset
-- statement:
--   The Adelic U construction uses the cyl eq of subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsUniqueIsProdMeasureFinAway.lean#L25-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsUniqueIsProdMeasureFinAway.lean#L25-L35

import Mathlib
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_5c.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUniqueIsProdMeasureFinAway
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal ENNReal Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {G ι κ : Type} {H : ι → Type} {P : κ → Type} [Group G] [∀ i, Group (H i)] [∀ k, Group (P k)]
  (p : ∀ i, G →* H i) (q : ∀ k, G →* P k) (K : ∀ k, Subgroup (P k))
open Classical

theorem GlobalTheory.AdelicU.cyl_eq_of_subset {S S' : Finset κ} (h : S ⊆ S') (A : ∀ i, Set (H i)) (B : ∀ k, Set (P k)) :
    cyl p q K S A B = cyl p q K S' A fun k => if k ∈ S then B k else K k := by sorry
