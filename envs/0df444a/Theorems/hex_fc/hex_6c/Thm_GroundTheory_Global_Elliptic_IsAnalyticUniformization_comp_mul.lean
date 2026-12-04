-- Prove2me | Theorems.hex_fc.hex_6c.Thm_GroundTheory_Global_Elliptic_IsAnalyticUniformization_comp_mul
-- name    : GroundTheory.Global.Elliptic.IsAnalyticUniformization.comp_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:42:34.854439+00:00
-- url     : https://prove2.me/theorems/fc6cecf5-8a7f-5b53-996d-60218e2c22de
-- title:
--   Is Analytic Uniformization: comp mul
-- statement:
--   The Is Analytic Uniformization construction uses the comp mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticUniformization.lean#L181-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticUniformization.lean#L181-L203

import Mathlib
import Definitions.hex_56.hex_dc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionIso
import Definitions.hex_22.hex_2c.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariantHomothety
import Definitions.hex_d4.hex_8b.Def_GroundTheory_GlobalFields_ComplexMultiplication_EllipticConstant
import Definitions.hex_fc.hex_ad.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformization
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

theorem GroundTheory.Global.Elliptic.IsAnalyticUniformization.comp_mul {Λ Λ' : Submodule ℤ ℂ} {E : WeierstrassCurve ℂ}
    {f : ℂ →+ E.toAffine.Point} (hf : IsAnalyticUniformization Λ f) {c : ℂ} (hc : c ≠ 0)
    (hΛ : ∀ z, z ∈ Λ' ↔ c * z ∈ Λ) :
    IsAnalyticUniformization Λ' (f.comp (AddMonoidHom.mulLeft c)) := by sorry
