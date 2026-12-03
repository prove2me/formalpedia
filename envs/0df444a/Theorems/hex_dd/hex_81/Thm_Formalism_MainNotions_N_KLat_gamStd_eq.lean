-- Prove2me | Theorems.hex_dd.hex_81.Thm_Formalism_MainNotions_N_KLat_gamStd_eq
-- name    : Formalism.MainNotions.N.KLat.gamStd_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T18:36:06.020598+00:00
-- url     : https://prove2.me/theorems/dd8143ed-a612-51fc-b177-79d8fa37dbf1
-- title:
--   KLat: gam Std eq
-- statement:
--   The KLat construction uses the gam Std eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FgTopContinuousLinearMap.lean#L248-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FgTopContinuousLinearMap.lean#L248-L258

import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Definitions.hex_6a.hex_fc.Def_Formalism_AdmissibleDesigns_FgTopContinuousLinearMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KLat
open Matrix
open Formalism.NG Formalism.RepresentationBoundsCohomology.LOC Formalism.RepresentationBoundsCohomology.FIN Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology ReciprocityTheory.Gal
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop)
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {n : Type} [Fintype n] [DecidableEq n]

theorem Formalism.MainNotions.N.KLat.gamStd_eq (t : n → O) (m : n → KO O) :
    gamStd t m = pairKO (pairStd (O := O) (n := n)) (latT (O := O) (n := n)) (uStd m) (vStd t) := by sorry
