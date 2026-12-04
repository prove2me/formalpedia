-- Prove2me | Theorems.hex_fb.hex_44.Thm_Formalism_MainNotions_BesselDiscreteSeries_dimVlam_pos_of_strictAnti
-- name    : Formalism.MainNotions.BesselDiscreteSeries.dimVlam_pos_of_strictAnti
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:29:54.111595+00:00
-- url     : https://prove2.me/theorems/fb445e04-e67a-5208-9492-8a2e79ef10f9
-- title:
--   Bessel Discrete Series: dim Vlam pos of strict Anti
-- statement:
--   The Bessel Discrete Series construction uses the dim Vlam pos of strict Anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/BesselDiscreteSeries/FdegUniqG.lean#L20-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/BesselDiscreteSeries/FdegUniqG.lean#L20-L36

import Definitions.hex_41.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TiesGen
import Definitions.hex_88.hex_53.Def_Formalism_LocalRingCardinality_SpanPowerMembership_SignSplitEquivInl
import Definitions.hex_97.hex_7c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_HaarDensityNeZero
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_de.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdCons
import Definitions.hex_03.hex_76.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaDensityUnique
import Definitions.hex_51.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_ProdSubLtEqFactorial
import Definitions.hex_c2.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_PsiFor
import Definitions.hex_8a.hex_f8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_StdGapOfGapLap
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_be.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_FdegUniqG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselDiscreteSeries
open Formalism.BasicNotions.Examples₂ Formalism.MainNotions.S

theorem Formalism.MainNotions.BesselDiscreteSeries.dimVlam_pos_of_strictAnti {n : ℕ} {lam : Fin n → ℝ} (hlam : StrictAnti lam) :
    0 < ReciprocityTheory.ChartRestriction.DS.dimVlam lam := by sorry
