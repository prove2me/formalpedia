-- Prove2me | Theorems.hex_ec.hex_b0.Thm_GlobalTheory_LocalIsomAt_infinite_norm_one
-- name    : GlobalTheory.LocalIsomAt.infinite_norm_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:05:39.948607+00:00
-- url     : https://prove2.me/theorems/ecb0d41c-ba9d-534f-8d9b-8a4f118d9115
-- title:
--   Local Isom At: infinite norm one
-- statement:
--   The Local Isom At construction uses the infinite norm one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsCoprimeScaledIsometrySameSignature.lean#L134-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsCoprimeScaledIsometrySameSignature.lean#L134-L154

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_3b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsScaledIsometry
import Definitions.hex_88.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasseNormTheoremQuadraticExtension
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
import Definitions.hex_ec.hex_30.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryGroupWeakApproximationAtPrimes
import Definitions.hex_ba.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCoprimeScaledIsometrySameSignature
import Theorems.hex_0c.hex_4f.Thm_GlobalTheory_UnRep_infinite_norm_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Matrix
open GlobalTheory GlobalTheory.LocalIsomAt
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus GlobalTheory.GenusSelfDual
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.LocalIsomAt.infinite_norm_one (E : Type) [Field E] [NumberField E] [IsCMField E] :
    {x : E | x * cc x = 1}.Infinite := by sorry
