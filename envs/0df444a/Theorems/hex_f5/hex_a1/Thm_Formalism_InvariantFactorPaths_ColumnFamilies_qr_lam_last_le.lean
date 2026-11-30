-- Prove2me | Theorems.hex_f5.hex_a1.Thm_Formalism_InvariantFactorPaths_ColumnFamilies_qr_lam_last_le
-- name    : Formalism.InvariantFactorPaths.ColumnFamilies.qr_lam_last_le
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T04:05:29.399891+00:00
-- url     : https://prove2.me/theorems/f5a13b03-60f9-4861-9d23-b53f501a83af
-- title:
--   Column Families: qr lam last le
-- statement:
--   The Column Families construction uses the qr lam last le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/DualWeylCoordinates/DualWeylProofs/HighestWeightIntegral.lean#L73-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/DualWeylCoordinates/DualWeylProofs/HighestWeightIntegral.lean#L73-L80

import Definitions.hex_32.hex_cc.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_HighestWeightSpaceFinite
import Definitions.hex_28.hex_5c.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_HighestWeightIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.ColumnFamilies
variable {m : ℕ} [NeZero m] {lam : Fin (m + 1) → ℤ} {nu : Fin m → ℤ}

theorem Formalism.InvariantFactorPaths.ColumnFamilies.qr_lam_last_le (hi : Interl lam nu) : lam (Fin.last m) ≤ nu (lastIdx m) := by sorry
