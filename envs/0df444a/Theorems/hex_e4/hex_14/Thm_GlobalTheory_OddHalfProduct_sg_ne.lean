-- Prove2me | Theorems.hex_e4.hex_14.Thm_GlobalTheory_OddHalfProduct_sg_ne
-- name    : GlobalTheory.OddHalfProduct.sg_ne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:26:39.383793+00:00
-- url     : https://prove2.me/theorems/e414e214-3430-4f0f-b720-4673662f5a4a
-- title:
--   Odd Half Product: sg ne
-- statement:
--   The Odd Half Product construction uses the sg ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeierstrassPOddMulSubTwoTorsionProduct.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeierstrassPOddMulSubTwoTorsionProduct.lean#L36-L37

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_af.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeierstrassPOddMulSubTwoTorsionProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM
noncomputable section
open GlobalTheory GlobalTheory.OddHalfProduct
open Formalism.L2.Th1.F

theorem GlobalTheory.OddHalfProduct.sg_ne (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) : sgStar L z ≠ 0 := by sorry
