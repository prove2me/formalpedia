-- Prove2me | Theorems.hex_fa.hex_13.Thm_GlobalTheory_OddHalfProduct_qf_ne
-- name    : GlobalTheory.OddHalfProduct.qf_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:24:50.241605+00:00
-- url     : https://prove2.me/theorems/fa13feff-c1c2-55ac-85c9-041d9d36a03e
-- title:
--   Odd Half Product: qf ne
-- statement:
--   The Odd Half Product construction uses the qf ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeierstrassPOddMulSubTwoTorsionProduct.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeierstrassPOddMulSubTwoTorsionProduct.lean#L23-L26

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

theorem GlobalTheory.OddHalfProduct.qf_ne (L : PeriodPair) (y ω : ℂ) : qf L y ω ≠ 0 := by sorry
