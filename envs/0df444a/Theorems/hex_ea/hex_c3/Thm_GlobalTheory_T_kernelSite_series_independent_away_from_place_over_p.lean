-- Prove2me | Theorems.hex_ea.hex_c3.Thm_GlobalTheory_T_kernelSite_series_independent_away_from_place_over_p
-- name    : GlobalTheory.T.kernelSite_series_independent_away_from_place_over_p
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T02:44:23.473761+00:00
-- url     : https://prove2.me/theorems/eac337f7-5050-5131-a4a0-fbfefce4e1c2
-- title:
--   T: kernel Site series independent away from place over p
-- statement:
--   The T construction uses the kernel Site series independent away from place over p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelSiteSeriesIndependentAwayFromPlaceOverPStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelSiteSeriesIndependentAwayFromPlaceOverPStatement.lean#L8-L9

import Mathlib
import Definitions.hex_c0.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteSeriesIndependentAwayFromPlaceOverP
import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingY
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_52.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteSeriesIndependentAwayFromPlaceOverPStatement
import Theorems.hex_59.hex_7a.Thm_Formalism_L2_Th1_B_E2_cX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.KerInert GlobalTheory.TwV
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kernelSite_series_independent_away_from_place_over_p : AllSites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S => J.Dict std → S.Away) := by sorry
