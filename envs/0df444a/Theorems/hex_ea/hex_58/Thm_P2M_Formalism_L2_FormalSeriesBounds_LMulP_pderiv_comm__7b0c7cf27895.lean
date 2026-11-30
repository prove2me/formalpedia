-- Prove2me | Theorems.hex_ea.hex_58.Thm_P2M_Formalism_L2_FormalSeriesBounds_LMulP_pderiv_comm__7b0c7cf27895
-- name    : P2M_Formalism_L2_FormalSeriesBounds_LMulP_pderiv_comm__7b0c7cf27895
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:18:55.964829+00:00
-- url     : https://prove2.me/theorems/ea588247-93e4-54a2-ac2a-948bd6a448bd
-- title:
--   P2 M Formalism L2 Formal Series Bounds LMul P pderiv comm  7b0c7cf27895: P2 M Formalism L2 Formal Series Bounds LMul P pderiv comm  7b0c7cf27895
-- statement:
--   The P2 M Formalism L2 Formal Series Bounds LMul P pderiv comm  7b0c7cf27895 construction uses the P2 M Formalism L2 Formal Series Bounds LMul P pderiv comm  7b0c7cf27895 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/CoordinatePointConstantCoeff.lean#L17-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/CoordinatePointConstantCoeff.lean#L17-L28

import Definitions.hex_9f.hex_d5.Def_Formalism_LocalToGlobal_CharacterGerms_UnitSeriesFrobenius
import Definitions.hex_7e.hex_8a.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffPowCharFrobenius
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_59.hex_6d.Def_Formalism_LocalToGlobal_CharacterGerms_CoordinatePointConstantCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.LMulP
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries PartialDerivEval

theorem P2M_Formalism_L2_FormalSeriesBounds_LMulP_pderiv_comm__7b0c7cf27895 {σ K : Type} [CommRing K] (i j : σ) (f : MvPowerSeries σ K) :
    pderiv K i (pderiv K j f) = pderiv K j (pderiv K i f) := by sorry

alias «Formalism».«L2».«FormalSeriesBounds».«LMulP».«pderiv_comm'» := P2M_Formalism_L2_FormalSeriesBounds_LMulP_pderiv_comm__7b0c7cf27895
