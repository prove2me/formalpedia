-- Prove2me | Theorems.hex_f5.hex_6f.Thm_Formalism_FourierDecayAlt_P_G_bessel_integral_convergence_of_growth
-- name    : Formalism.FourierDecayAlt.P.G.bessel_integral_convergence_of_growth
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:17:01.657663+00:00
-- url     : https://prove2.me/theorems/f56f99be-26c1-539b-a2ef-502684a6f7c9
-- title:
--   G: bessel integral convergence of growth
-- statement:
--   The G construction uses the bessel integral convergence of growth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/BesselParameterIntegrals/BesselOrbitConvolutions/BeConv.lean#L14-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/BesselParameterIntegrals/BesselOrbitConvolutions/BeConv.lean#L14-L57

import Definitions.hex_0d.hex_14.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_BesselNonvanishingReduction
import Definitions.hex_cf.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_BesselIntegralConvergenceOfGrowth
import Definitions.hex_c0.hex_a8.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_BeConv
import Theorems.hex_9c.hex_80.Thm_Formalism_FourierDecayAlt_P_bessel_integral_convergence_of_growth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.QuantumDeterminants
open Formalism.FourierDecayAlt.P.G

theorem Formalism.FourierDecayAlt.P.G.bessel_integral_convergence_of_growth (hGS : Formalism.FourierDecayAlt.ThreeDimData.GrowthS) : CompanionTheory.D.Upq.BesselFunctionalConstruction.BeConv := by sorry
