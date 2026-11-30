-- Prove2me | Theorems.hex_e7.hex_ee.Thm_MassDataIdxLatFree_int_mem
-- name    : MassDataIdxLatFree.int_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:54:30.014107+00:00
-- url     : https://prove2.me/theorems/e7ee6be1-d0d8-5f9a-955c-e19154754974
-- title:
--   Mass Data Idx Lat Free: int mem
-- statement:
--   The Mass Data Idx Lat Free construction uses the int mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/LatFreeHolds.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/LatFreeHolds.lean#L15-L20

import Mathlib
import Definitions.hex_d7.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LatBasisAllOf
import Definitions.hex_c9.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ExistsGl
import Definitions.hex_e0.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SpanTopFamily
import Definitions.hex_a1.hex_f8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LatFreeHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxLatFree
open NumberField
variable {E K : Type} [Field E] [NumberField E] [Field K] (O : ValuationSubring K) (ι : E →+* K)
  {n : Type} [Fintype n] [DecidableEq n]

theorem MassDataIdxLatFree.int_mem (a : 𝓞 E) : ι (a : E) ∈ O := by sorry
