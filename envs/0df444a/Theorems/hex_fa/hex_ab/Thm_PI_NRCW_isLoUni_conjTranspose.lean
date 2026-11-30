-- Prove2me | Theorems.hex_fa.hex_ab.Thm_PI_NRCW_isLoUni_conjTranspose
-- name    : PI.NRCW.isLoUni_conjTranspose
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:44:29.094613+00:00
-- url     : https://prove2.me/theorems/faab4b13-d92e-5bb1-9abc-8a1f24d9d5fe
-- title:
--   NRCW: is Lo Uni conj Transpose
-- statement:
--   The NRCW construction uses the is Lo Uni conj Transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationChange/IsLoUniConjTranspose.lean#L104-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationChange/IsLoUniConjTranspose.lean#L104-L109

import Mathlib
import Definitions.hex_84.hex_12.Def_Formalism_PeriodIntegrals_PairValDefs
import Definitions.hex_7f.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_IsLoUniConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.NRCW
open Formalism.MainNotions.S PI.PairValDefs Matrix
variable {K : Type} [Field K] [NumberField K]
variable [StarRing K]

theorem PI.NRCW.isLoUni_conjTranspose {N : ℕ} {U : Matrix (Fin N) (Fin N) K} (hU : IsUpUni U) : IsLoUni Uᴴ := by sorry
