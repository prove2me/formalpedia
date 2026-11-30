-- Prove2me | Theorems.hex_e3.hex_9a.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_ord_fprod
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePE0.ord_fprod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:16:16.570274+00:00
-- url     : https://prove2.me/theorems/e39a7679-2fb3-4993-aae2-b7167ee7c1c7
-- title:
--   Row Tie PE0: ord fprod
-- statement:
--   The Row Tie PE0 construction uses the ord fprod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/CoeffSubstEqSum.lean#L312-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/CoeffSubstEqSum.lean#L312-L322

import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_79.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffSubstEqSum
import Theorems.hex_c2.hex_ac.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_prod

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
open Formalism.L2.FormalSeriesBounds.RowTiePE0
variable {C : Type} [Field C] {V : VF C} {σ : Type}

theorem Formalism.L2.FormalSeriesBounds.RowTiePE0.ord_fprod {τ : Type} {a : σ → MvPowerSeries τ C} (ha : ∀ s, constantCoeff (a s) = 0) (d : σ →₀ ℕ) :
    Ord (Finsupp.degree d) (d.prod fun s e => a s ^ e) := by sorry
