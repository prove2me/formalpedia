-- Prove2me | Theorems.hex_e4.hex_2f.Thm_Formalism_MainNotions_LeviCoordinates_rr_locFin_of_integrable
-- name    : Formalism.MainNotions.LeviCoordinates.rr_locFin_of_integrable
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:22:30.095144+00:00
-- url     : https://prove2.me/theorems/e42f4909-deef-5568-9233-53adb9937bf8
-- title:
--   Levi Coordinates: rr loc Fin of integrable
-- statement:
--   The Levi Coordinates construction uses the rr loc Fin of integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CovolumeIndependentOfFundamentalDomain.lean#L13-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CovolumeIndependentOfFundamentalDomain.lean#L13-L25

import Definitions.hex_44.hex_24.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelConditionsIffWithoutRegularRep
import Definitions.hex_c7.hex_85.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CovolumeIndependentOfFundamentalDomain
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Set Topology
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma

theorem Formalism.MainNotions.LeviCoordinates.rr_locFin_of_integrable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [μ.IsMulLeftInvariant] (e : G → ℂ) (hl : IsLocallyConstant e) (hi : Integrable e μ)
    (h1 : e 1 ≠ 0) : IsLocallyFiniteMeasure μ := by sorry
