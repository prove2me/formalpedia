-- Prove2me | Theorems.hex_f9.hex_e9.Thm_Formalism_MainStatements_RowRest_uniform_restriction_of_finite_energy
-- name    : Formalism.MainStatements.RowRest.uniform_restriction_of_finite_energy
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:20:29.663099+00:00
-- url     : https://prove2.me/theorems/f9e94584-d62e-5bf5-8ce7-09d37793db8d
-- title:
--   Row Rest: uniform restriction of finite energy
-- statement:
--   The Row Rest construction uses the uniform restriction of finite energy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/UniformLocalFormulas/UniformRestrictionOfFiniteEnergy.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/UniformLocalFormulas/UniformRestrictionOfFiniteEnergy.lean#L9-L10

import Definitions.hex_3f.hex_74.Def_CompanionTheory_AutomorphicTheory_UniformLocalFormulas_UniformRestrictionOfEnergy
import Definitions.hex_99.hex_bf.Def_CompanionTheory_AutomorphicTheory_UniformLocalFormulas_CovarianceFormula
import Definitions.hex_01.hex_2b.Def_CompanionTheory_AutomorphicTheory_UniformLocalFormulas_RankOneTermInvariant
import Definitions.hex_81.hex_c5.Def_CompanionTheory_AutomorphicTheory_UniformLocalFormulas_UniformRestrictionOfFiniteEnergy
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainStatements Formalism.MainStatements.RowRest

theorem Formalism.MainStatements.RowRest.uniform_restriction_of_finite_energy (hE : EnergyFin) : Formalism.L2.SG.Pf.ThmBChain6.AmplitudeBoundsAllChoicesUniform := by sorry
