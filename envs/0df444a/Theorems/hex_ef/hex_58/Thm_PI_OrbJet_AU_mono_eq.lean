-- Prove2me | Theorems.hex_ef.hex_58.Thm_PI_OrbJet_AU_mono_eq
-- name    : PI.OrbJet.AU.mono_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:47:28.359322+00:00
-- url     : https://prove2.me/theorems/ef58a6e3-687b-5197-814f-e1cb45518b5e
-- title:
--   AU: mono eq
-- statement:
--   The AU construction uses the mono eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetDegreeBound/ProdMonomialOne.lean#L161-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetDegreeBound/ProdMonomialOne.lean#L161-L167

import Definitions.hex_5e.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_JetTdegEqDegree
import Definitions.hex_7a.hex_63.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_ProdMonomialOne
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
open PI PI.OrbJet PI.OrbJet.AU
open Formalism.BasicNotions Formalism.MainNotions.G MvPowerSeries Finsupp PI.OrbJet PI.OrbJet.OrbW PI.OrbShared
variable (D : D7) (p : ℕ) [Fact p.Prime]

theorem PI.OrbJet.AU.mono_eq {γ : Type} {R : Finset (Pl D)} (hR : IsReps D p R) (m : Pl D × γ →₀ ℕ) :
    (monomial m (1 : ℂ_[p]) : MvPowerSeries (Pl D × γ) ℂ_[p]) =
      ∏ r ∈ R, rename (pE D p r γ) (monomial (resM D p r m) 1) := by sorry
