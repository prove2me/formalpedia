-- Prove2me | Theorems.hex_f1.hex_f2.Thm_UpperTheory_Esk_InverseSeriesLemmas_tsum_ofReal_inv
-- name    : UpperTheory.Esk.InverseSeriesLemmas.tsum_ofReal_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:15:45.051904+00:00
-- url     : https://prove2.me/theorems/f1f20e02-32e8-4fd0-8dc7-c0df1fa2efbc
-- title:
--   Inverse Series Lemmas: tsum of Real inv
-- statement:
--   The Inverse Series Lemmas construction uses the tsum of Real inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/InverseSeriesSummable.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/InverseSeriesSummable.lean#L18-L23

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_f4.hex_b7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_InverseSeriesSummable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.InverseSeriesLemmas

theorem UpperTheory.Esk.InverseSeriesLemmas.tsum_ofReal_inv {G Y : Type} [Group G] [MeasurableSpace Y] [MulAction G Y] (b : Y → ℝ)
    (hb : IsCut G b) (y : Y) : ∑' g : G, ENNReal.ofReal (b (g⁻¹ • y)) = 1 := by sorry
