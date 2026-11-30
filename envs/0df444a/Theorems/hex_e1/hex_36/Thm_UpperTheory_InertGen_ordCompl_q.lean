-- Prove2me | Theorems.hex_e1.hex_36.Thm_UpperTheory_InertGen_ordCompl_q
-- name    : UpperTheory.InertGen.ordCompl_q
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:10:04.961537+00:00
-- url     : https://prove2.me/theorems/e136f665-4e6f-53f8-9a3e-1181a47b0eed
-- title:
--   Inert Gen: ord Compl q
-- statement:
--   The Inert Gen construction uses the ord Compl q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/InertGen.lean#L167-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/InertGen.lean#L167-L178

import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_e6.hex_f6.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_CycBasic
import Definitions.hex_c1.hex_62.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_InertGen
import Theorems.hex_6a.hex_f2.Thm_Formalism_HC_D7_ordCompl_q

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField
noncomputable section
open UpperTheory UpperTheory.InertGen
open Formalism.HC Formalism.FrobeniusOrbits Formalism.BasicNotions
variable {R : Ranks} (H : Host R)

theorem UpperTheory.InertGen.ordCompl_q : ordCompl[H.q] H.condN = H.QS * H.d := by sorry
