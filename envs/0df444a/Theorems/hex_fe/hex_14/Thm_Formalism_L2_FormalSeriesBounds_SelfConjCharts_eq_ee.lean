-- Prove2me | Theorems.hex_fe.hex_14.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_eq_ee
-- name    : Formalism.L2.FormalSeriesBounds.SelfConjCharts.eq_ee
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:33:23.756194+00:00
-- url     : https://prove2.me/theorems/fe145115-25bd-5c89-b52b-d51eddf54078
-- title:
--   Self Conj Charts: eq ee
-- statement:
--   The Self Conj Charts construction uses the eq ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/AlongCvSmul.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/AlongCvSmul.lean#L25-L27

import Definitions.hex_be.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_PowerSeriesFrobeniusCongruence
import Definitions.hex_31.hex_fd.Def_Formalism_SharpRestriction_GrowthBounds_CoeffIdentityPlainChartOfThree
import Definitions.hex_e9.hex_12.Def_Formalism_LocalToGlobal_CharacterGerms_TripleSubstSecondCoordinate
import Definitions.hex_64.hex_5d.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartAdd
import Definitions.hex_39.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_AlongCvSmul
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
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.SelfConjCharts
open MaximalIdealCongruence MvPowerSeries
variable {C : Type} [Field C] {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]

theorem Formalism.L2.FormalSeriesBounds.SelfConjCharts.eq_ee (μ : Fin 2 →₀ ℕ) : μ = ee (μ 0) (μ 1) := by sorry
