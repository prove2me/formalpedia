-- Prove2me | Theorems.hex_e5.hex_b5.Thm_PI_OrbJet_OrbW_hasSubst_jet
-- name    : PI.OrbJet.OrbW.hasSubst_jet
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:47:49.091759+00:00
-- url     : https://prove2.me/theorems/e5b591e2-3d71-5290-8f15-1dd47a9c4471
-- title:
--   Orb W: has Subst jet
-- statement:
--   The Orb W construction uses the has Subst jet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetRestriction/RestrictedJetEquation.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetRestriction/RestrictedJetEquation.lean#L20-L21

import Definitions.hex_50.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetRestriction_ConstantCoeffZeroOfVanishing
import Definitions.hex_40.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetRestriction_RestrictedJetEquation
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

theorem PI.OrbJet.OrbW.hasSubst_jet (l d : ℕ) [Fact l.Prime] [NeZero d] {N0 N1 : ℕ} :
    HasSubst (jetLogG l d (β := Fin N0 × Fin N1)) := by sorry
