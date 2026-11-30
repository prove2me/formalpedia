-- Prove2me | Theorems.hex_ef.hex_a7.Thm_GlobalTheory_RadicalAlg_finrank_mapsInto
-- name    : GlobalTheory.RadicalAlg.finrank_mapsInto
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:26:35.518603+00:00
-- url     : https://prove2.me/theorems/efa7d736-7f61-5f3d-8ac9-ca38e973fe04
-- title:
--   Radical Alg: finrank maps Into
-- statement:
--   The Radical Alg construction uses the finrank maps Into property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi.lean#L25-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi.lean#L25-L54

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_f2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqSumEqSumSqAddTwoMulSumLt
import Definitions.hex_3a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.RadicalAlg
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem GlobalTheory.RadicalAlg.finrank_mapsInto (U T : Submodule K V) :
    (Module.finrank K (mapsInto U T) : ℤ) = (Module.finrank K V : ℤ) ^ 2 -
      Module.finrank K U * ((Module.finrank K V : ℤ) - Module.finrank K T) := by sorry
