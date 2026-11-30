-- Prove2me | Theorems.hex_ff.hex_23.Thm_PI_OrbJet_OrbW_constant_coeff_zero_of_vanishing_alt
-- name    : PI.OrbJet.OrbW.constant_coeff_zero_of_vanishing_alt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:47:48.620645+00:00
-- url     : https://prove2.me/theorems/ff23c7fc-59fd-5ab1-be99-4648234ca1ad
-- title:
--   Orb W: constant coeff zero of vanishing alt
-- statement:
--   The Orb W construction uses the constant coeff zero of vanishing alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetRestriction/ConstantCoeffZeroOfVanishing.lean#L69-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetRestriction/ConstantCoeffZeroOfVanishing.lean#L69-L74

import Definitions.hex_e7.hex_53.Def_Formalism_PeriodIntegrals_OrbRestr
import Definitions.hex_b1.hex_3b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_KillSubst
import Definitions.hex_52.hex_e2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_OrbEmb
import Definitions.hex_50.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetRestriction_ConstantCoeffZeroOfVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.OrbJet PI.OrbJet.OrbW
open Formalism.BasicNotions Formalism.MainNotions.G MvPowerSeries Finsupp PI.OrbJet PI.OrbShared
variable {σ τ υ R : Type*} [CommRing R]

theorem PI.OrbJet.OrbW.constant_coeff_zero_of_vanishing_alt (l d : ℕ) [Fact l.Prime] [NeZero d] (be : MvPowerSeries (ZMod d) ℂ_[l]) (h : OJ.B3 l d be) :
    constantCoeff be = 0 := by sorry
