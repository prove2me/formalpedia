-- Prove2me | Theorems.hex_fe.hex_45.Thm_Formalism_L2_Col_factorial_sum_le_pow_mul_prod
-- name    : Formalism.L2.Col.factorial_sum_le_pow_mul_prod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:01:05.065727+00:00
-- url     : https://prove2.me/theorems/fe45a2b5-91e9-5f96-af23-d452583f7d59
-- title:
--   Col: factorial sum le pow mul prod
-- statement:
--   The Col construction uses the factorial sum le pow mul prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FactorialSumLePowMulProd.lean#L34-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FactorialSumLePowMulProd.lean#L34-L45

import Mathlib
import Definitions.hex_d2.hex_3a.Def_Formalism_LocalToGlobal_Columns_BrzoPairAtZeroRight
import Definitions.hex_81.hex_52.Def_Formalism_LocalToGlobal_Columns_BzdConjTTranspose
import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Definitions.hex_61.hex_fc.Def_Formalism_LocalToGlobal_Columns_FactorialSumLePowMulProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory Formalism.HN Formalism.HermitianLattices.TraceIntegrality

theorem Formalism.L2.Col.factorial_sum_le_pow_mul_prod {k : ℕ} (a : Fin k → ℕ) : (∑ i, a i).factorial ≤ k ^ (∑ i, a i) * ∏ i, (a i).factorial := by sorry
