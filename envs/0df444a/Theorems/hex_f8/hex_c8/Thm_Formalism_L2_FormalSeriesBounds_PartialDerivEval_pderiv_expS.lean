-- Prove2me | Theorems.hex_f8.hex_c8.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_pderiv_expS
-- name    : Formalism.L2.FormalSeriesBounds.PartialDerivEval.pderiv_expS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T07:53:32.46229+00:00
-- url     : https://prove2.me/theorems/f8c8e725-3a90-42f3-84b4-3ed254a55a06
-- title:
--   Partial Deriv Eval: pderiv exp S
-- statement:
--   The Partial Deriv Eval construction uses the pderiv exp S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePGerm.lean#L169-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePGerm.lean#L169-L171

import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.PartialDerivEval
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.PartialDerivEval.pderiv_expS {n : ℕ} {g : PS C n dd} (hg : constantCoeff g = 0) (q : Fin n × Fin dd) :
    pderiv C q (FB.expS C g) = FB.expS C g * pderiv C q g := by sorry
