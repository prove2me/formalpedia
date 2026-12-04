-- Prove2me | Theorems.hex_f2.hex_dc.Thm_Formalism_L2_SG_ResidEvFree_not_dvd_of_mod
-- name    : Formalism.L2.SG.ResidEvFree.not_dvd_of_mod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:21:05.516377+00:00
-- url     : https://prove2.me/theorems/f2dc8f6c-c2bb-57e9-afea-d56d25a731fc
-- title:
--   Resid Ev Free: not dvd of mod
-- statement:
--   The Resid Ev Free construction uses the not dvd of mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ResidEvFree.lean#L21-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ResidEvFree.lean#L21-L33

import Definitions.hex_6b.hex_1f.Def_Formalism_SharpRestriction_SmoothDesignExistence_ClosedLinkSOfClosedPeriodAndFiltration
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_7a.hex_1a.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLu
import Definitions.hex_1f.hex_8b.Def_Formalism_LocalToGlobal_GlobalTheory_GL2_ModEqOfNormOneMod
import Definitions.hex_2a.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ResidEvFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.ResidEvFree
open Formalism.MainNotions.ShortIntervalPrimes Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion
open NumberField Ideal

theorem Formalism.L2.SG.ResidEvFree.not_dvd_of_mod {N p : ℕ} (hN : 0 < N) (hp : p.Prime) (h : p % N = 1 % N) : ¬ p ∣ N := by sorry
