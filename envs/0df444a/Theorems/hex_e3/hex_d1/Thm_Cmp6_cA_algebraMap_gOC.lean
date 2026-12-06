-- Prove2me | Theorems.hex_e3.hex_d1.Thm_Cmp6_cA_algebraMap_gOC
-- name    : Cmp6.cA_algebraMap_gOC
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:08:43.463759+00:00
-- url     : https://prove2.me/theorems/e3d144d1-7a69-51f4-8860-85bfbaf4a6a2
-- title:
--   Cmp6: c A algebra Map g OC
-- statement:
--   The Cmp6 construction uses the c A algebra Map g OC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/AinfAlgebraMaps/CAAlgebraMapGOC.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/AinfAlgebraMaps/CAAlgebraMapGOC.lean#L39-L43

import Mathlib
import Definitions.hex_0b.hex_fd.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_AcrisNAlgebraMapAinf
import Definitions.hex_89.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_UniformContinuousConstSMulOfIsIsometricSMul
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_53.hex_fe.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_AinfAlgebraMaps_CAAlgebraMapGOC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge
open Formalism.BasicNotions.Loc (GQ)
open Cmp6
variable (l : ℕ) [Fact l.Prime]

theorem Cmp6.cA_algebraMap_gOC (g : GQ l) (w : Reformulated.AutPerF.Ainf l (OC l)) :
    cA l (Reformulated.AutPerF.Acris.map l (gOC l g) (algebraMap _ (Reformulated.AutPerF.Acris l (OC l)) w)) =
      ACris.galCris (Formalism.Per6.toBot g) (cA l (algebraMap _ (Reformulated.AutPerF.Acris l (OC l)) w)) := by sorry
