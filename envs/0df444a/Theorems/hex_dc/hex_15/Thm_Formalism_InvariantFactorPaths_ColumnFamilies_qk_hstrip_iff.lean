-- Prove2me | Theorems.hex_dc.hex_15.Thm_Formalism_InvariantFactorPaths_ColumnFamilies_qk_hstrip_iff
-- name    : Formalism.InvariantFactorPaths.ColumnFamilies.qk_hstrip_iff
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T03:51:09.016276+00:00
-- url     : https://prove2.me/theorems/dc152f7f-5e7b-410a-b4f9-527ac2afe80f
-- title:
--   Column Families: qk hstrip iff
-- statement:
--   The Column Families construction uses the qk hstrip iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/DualWeylCoordinates/DualWeylProofs/CntSym.lean#L24-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/DualWeylCoordinates/DualWeylProofs/CntSym.lean#L24-L34

import Definitions.hex_ad.hex_05.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_ExtendedColumns
import Definitions.hex_ea.hex_e7.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_CntSym
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.ColumnFamilies
open Formalism.InvariantFactorPaths.GelfandTsetlinBases (dGT)

theorem Formalism.InvariantFactorPaths.ColumnFamilies.qk_hstrip_iff {n : ℕ} (nu mu : Fin n → ℤ) (b : ℕ) : HStrip nu mu b ↔ Formalism.InvariantFactorPaths.GelfandTsetlinBases.HStrip mu nu b := by sorry
