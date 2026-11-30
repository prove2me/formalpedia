-- Prove2me | Theorems.hex_dd.hex_86.Thm_GlobalTheory_IdemCompare_different_iff
-- name    : GlobalTheory.IdemCompare.different_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:31:22.946802+00:00
-- url     : https://prove2.me/theorems/dd86d3df-bba6-4546-b483-c8fe1910f9b8
-- title:
--   Idem Compare: different iff
-- statement:
--   The Idem Compare construction uses the different iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IdemEvalAndDualDiffIff.lean#L172-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IdemEvalAndDualDiffIff.lean#L172-L178

import Mathlib
import Definitions.hex_61.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_IdemDen
import Definitions.hex_46.hex_cc.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_IntegralPartDecomposition
import Definitions.hex_1a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IdemEvalAndDualDiffIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NumberField nonZeroDivisors
open Module UniqueFactorizationMonoid IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.TB GlobalTheory.IndefiniteRowSideFullHecke.IntegralPartDecomposition
noncomputable section
open GlobalTheory GlobalTheory.IdemCompare
variable {E : Type} [Field E] [NumberField E] {C : Type} [Field C] [CharZero C]

theorem GlobalTheory.IdemCompare.different_iff {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ (𝓞 E))
    (τ : E →+* C) :
    (∀ δ ∈ differentIdeal ℤ (𝓞 E), ∀ i, IsIntegral ℤ ((δ : E) * trDual (ratBasis b) i)) ↔
      DifferentClaim b τ := by sorry
