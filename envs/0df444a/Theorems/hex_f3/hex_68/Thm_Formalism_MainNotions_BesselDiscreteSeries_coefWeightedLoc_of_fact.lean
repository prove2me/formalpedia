-- Prove2me | Theorems.hex_f3.hex_68.Thm_Formalism_MainNotions_BesselDiscreteSeries_coefWeightedLoc_of_fact
-- name    : Formalism.MainNotions.BesselDiscreteSeries.coefWeightedLoc_of_fact
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:54:34.166189+00:00
-- url     : https://prove2.me/theorems/f368fb9b-6f3a-52f8-81f4-a89bd05b5088
-- title:
--   Bessel Discrete Series: coef Weighted Loc of fact
-- statement:
--   The Bessel Discrete Series construction uses the coef Weighted Loc of fact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/BesselDiscreteSeries/CoefLocG.lean#L5-L5
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/BesselDiscreteSeries/CoefLocG.lean#L5-L5

import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_3a.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_CoefLocG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselDiscreteSeries

theorem Formalism.MainNotions.BesselDiscreteSeries.coefWeightedLoc_of_fact [Fact Formalism.L2.SG.SplitPrimeNormLemmas.CoefWeightedLoc] : Formalism.L2.SG.SplitPrimeNormLemmas.CoefWeightedLoc := by sorry
