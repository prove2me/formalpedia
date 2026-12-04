-- Prove2me | Theorems.hex_f7.hex_b5.Thm_GroundTheory_Global_Elliptic_IsAnalyticUniformization_omegaFun_order_nonneg_of_notMem
-- name    : GroundTheory.Global.Elliptic.IsAnalyticUniformization.omegaFun_order_nonneg_of_notMem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:42:30.846777+00:00
-- url     : https://prove2.me/theorems/f7b53041-e603-5ffc-9aab-b8f54ba952ca
-- title:
--   Is Analytic Uniformization: omega Fun order nonneg of not Mem
-- statement:
--   The Is Analytic Uniformization construction uses the omega Fun order nonneg of not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticUniformizationClassification.lean#L152-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticUniformizationClassification.lean#L152-L184

import Mathlib
import Definitions.hex_fc.hex_ad.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformization
import Definitions.hex_db.hex_c1.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformizationClassification
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Complex Filter Topology Set WeierstrassCurve GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {L L' : PeriodPair} {g : ℂ →+ (weierstrassCurve L').toAffine.Point}

theorem GroundTheory.Global.Elliptic.IsAnalyticUniformization.omegaFun_order_nonneg_of_notMem
    (hg : IsAnalyticUniformization L.lattice g) {z : ℂ} (hz : z ∉ L.lattice) :
    0 ≤ meromorphicOrderAt (omegaFun g) z := by sorry
