-- Prove2me | Theorems.hex_ee.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_Targets_multAt_eq_localMult_6fbd9e96ad2e
-- name    : P2M_GroundTheory_Heights__Heights_Targets_multAt_eq_localMult_6fbd9e96ad2e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:13:11.919952+00:00
-- url     : https://prove2.me/theorems/ee8d988d-a978-5209-a2c2-942cc725addf
-- title:
--   P2 M Ground Theory Heights  Heights Targets mult At eq local Mult 6fbd9e96ad2e: P2 M Ground Theory Heights  Heights Targets mult At eq local Mult 6fbd9e96ad2e
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets mult At eq local Mult 6fbd9e96ad2e construction uses the P2 M Ground Theory Heights  Heights Targets mult At eq local Mult 6fbd9e96ad2e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PChartSectionLength.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PChartSectionLength.lean#L34-L37

import Mathlib
import Definitions.hex_b7.hex_8f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StChartSectionLength
import Definitions.hex_fa.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StChartConeLength
import Definitions.hex_45.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFundCycleBaseChange
import Definitions.hex_d9.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LocalMultRadical
import Definitions.hex_cd.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LengthLocalizedModuleQuotient
import Definitions.hex_6f.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PComplexMinimalPrimesContract
import Definitions.hex_82.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPrimeComplexRadical
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_4a.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PChartSectionLength
import Theorems.hex_7e.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_localMult_map_of_flat_9840763cb348
import Theorems.hex_c8.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_map_eq_maximalIdeal_of_isRadical_fa5b08ef435e
import Theorems.hex_55.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_divSuppArith

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing multAt divSuppArith)
open GroundTheory.Heights₂.Heights (localMult localMult_map_of_flat map_eq_maximalIdeal_of_isRadical)
attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem P2M_GroundTheory_Heights__Heights_Targets_multAt_eq_localMult_6fbd9e96ad2e {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] (J W : Ideal (MRing ι))
    [W.IsPrime] : multAt J W = localMult J W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«multAt_eq_localMult» := P2M_GroundTheory_Heights__Heights_Targets_multAt_eq_localMult_6fbd9e96ad2e
