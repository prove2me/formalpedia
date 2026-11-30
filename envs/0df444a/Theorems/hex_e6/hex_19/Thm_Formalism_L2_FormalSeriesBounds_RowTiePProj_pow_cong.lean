-- Prove2me | Theorems.hex_e6.hex_19.Thm_Formalism_L2_FormalSeriesBounds_RowTiePProj_pow_cong
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePProj.pow_cong
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T17:14:34.689087+00:00
-- url     : https://prove2.me/theorems/e6191d46-881c-535b-b8f2-86f8387fd521
-- title:
--   Row Tie PProj: pow cong
-- statement:
--   The Row Tie PProj construction uses the pow cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePProjFB.lean#L32-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePProjFB.lean#L32-L48

import Definitions.hex_b8.hex_2e.Def_Formalism_LocalToGlobal_CharacterGerms_EndomorphismLimitIntegral
import Definitions.hex_11.hex_12.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePProjFB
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
open Formalism.L2.FormalSeriesBounds.RowTiePProj
open PartialDerivEval RowTiePE0
variable {O : Type} [CommRing O]

theorem Formalism.L2.FormalSeriesBounds.RowTiePProj.pow_cong {l : ℕ} (hl : 2 ≤ l) {ε : O} (hε : ∃ y, ε * ε - ε = (l : O) * y) (n : ℕ) :
    ((l : O) ^ (n + 1)) ∣ ε ^ l ^ (n + 1) - ε ^ l ^ n := by sorry
