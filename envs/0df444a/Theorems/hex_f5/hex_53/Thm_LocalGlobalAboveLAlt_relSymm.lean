-- Prove2me | Theorems.hex_f5.hex_53.Thm_LocalGlobalAboveLAlt_relSymm
-- name    : LocalGlobalAboveLAlt.relSymm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:54:19.788798+00:00
-- url     : https://prove2.me/theorems/f553ef26-5ec8-5987-88c5-9d53fdc9e3b4
-- title:
--   Local Global Above LAlt: rel Symm
-- statement:
--   The Local Global Above LAlt construction uses the rel Symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/TemperednessTransferOfLift.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/TemperednessTransferOfLift.lean#L14-L14

import Definitions.hex_f5.hex_75.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_Bridge
import Definitions.hex_13.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistenceOfSubgroupStatement
import Definitions.hex_de.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationsOfExistenceOfSubgroupStatement
import Definitions.hex_df.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationSymmetryStatement
import Mathlib
import Definitions.hex_b5.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationOperations
import Definitions.hex_18.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationInequalityAbelianStatement
import Definitions.hex_f5.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedRestrictionStatement
import Definitions.hex_40.hex_e9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_TemperednessTransferOfLift
import Theorems.hex_77.hex_94.Thm_GlobalTheory_CompanionTheory_RelSym_relSymm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LocalGlobalAboveLAlt

theorem LocalGlobalAboveLAlt.relSymm : RelSymm := by sorry
