-- Prove2me | Theorems.hex_ed.hex_d6.Thm_GlobalTheory_T_tensorPowerFirstFactorAdjoinFinset_isIntegral
-- name    : GlobalTheory.T.tensorPowerFirstFactorAdjoinFinset_isIntegral
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:45:55.629723+00:00
-- url     : https://prove2.me/theorems/edd60d47-eb7a-5316-974d-e065bae2bb7a
-- title:
--   T: tensor Power First Factor Adjoin Finset is Integral
-- statement:
--   The T construction uses the tensor Power First Factor Adjoin Finset is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorPowerFirstFactorAdjoinFinsetIsIntegralStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorPowerFirstFactorAdjoinFinsetIsIntegralStatement.lean#L8-L9

import Mathlib
import Definitions.hex_fd.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPowerFirstFactorAdjoinFinsetIsIntegral
import Mathlib
import Definitions.hex_74.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstAndFinite
import Definitions.hex_d1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPowerFirstFactorAdjoinFinsetIsIntegralStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tensorPowerFirstFactorAdjoinFinset_isIntegral : ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A] [Algebra.IsIntegral R A] (k : ℕ) (F : Finset A), Algebra.IsIntegral R (firstAndFinite R A k F) := by sorry
