-- Prove2me | Theorems.hex_eb.hex_98.Thm_PI_OrbJet_coeff_jetLogG
-- name    : PI.OrbJet.coeff_jetLogG
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:47:59.48527+00:00
-- url     : https://prove2.me/theorems/eb98d614-81cd-56d2-badf-0149ccbae697
-- title:
--   Orb Jet: coeff jet Log G
-- statement:
--   The Orb Jet construction uses the coeff jet Log G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitRestrictionDegreeOne/Lemmas.lean#L84-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitRestrictionDegreeOne/Lemmas.lean#L84-L86

import Definitions.hex_71.hex_06.Def_Formalism_PeriodIntegrals_OrbRestrOne
import Definitions.hex_b1.hex_3b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_KillSubst
import Definitions.hex_af.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitRestrictionDegreeOne_Lemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open PI PI.OrbJet
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G
open MvPowerSeries PI.OrbShared
variable {D : D7}

theorem PI.OrbJet.coeff_jetLogG (p : ℕ) [Fact p.Prime] (d : ℕ) {β : Type*} (v : ZMod d × β) (m : ZMod d × β →₀ ℕ) :
    coeff m (jetLogG p d v) = ∑ e ∈ Finset.range (JetTdeg m + 1),
      if m = Finsupp.single (v.1 - 2 * (e : ZMod d), v.2) ((p ^ 2) ^ e) then (((p : ℂ_[p]) ^ e)⁻¹) else 0 := by sorry
