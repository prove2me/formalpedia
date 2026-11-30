-- Prove2me | Theorems.hex_ec.hex_df.Thm_GlobalTheory_HTW_roomy_of_large
-- name    : GlobalTheory.HTW.roomy_of_large
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:36:25.25225+00:00
-- url     : https://prove2.me/theorems/ecdf58bb-659c-5fea-bce2-0addfe4124f6
-- title:
--   HTW: roomy of large
-- statement:
--   The HTW construction uses the roomy of large property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PageLargeScaleBoundsOfLargeScale.lean#L12-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PageLargeScaleBoundsOfLargeScale.lean#L12-L28

import Mathlib
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_8b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThinSizeDominatesAtLargeScaleStatement
import Definitions.hex_18.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TopSizeAddLeThreeHalvesScaleStatement
import Definitions.hex_b5.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ScaleLogMulLeSizeRatioStatement
import Definitions.hex_6b.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PageLargeScaleBoundsOfLargeScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.HTW

theorem GlobalTheory.HTW.roomy_of_large : ∀ eps C A : ℝ, 0 < eps → 100 ≤ C → ∃ x0 : ℝ, ∀ (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L), L.sc.eps = eps → P.CLw ≤ A → x0 ≤ L.sc.x → Roomy L C := by sorry
