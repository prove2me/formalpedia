-- Prove2me | Theorems.hex_e0.hex_82.Thm_Formalism_BranchingDeterminantCap_transferPart_of
-- name    : Formalism.BranchingDeterminantCap.transferPart_of
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T10:29:38.029501+00:00
-- url     : https://prove2.me/theorems/e08254a7-d555-496c-97f7-48e644edc02d
-- title:
--   Branching Determinant Cap: transfer Part of
-- statement:
--   The Branching Determinant Cap construction uses the transfer Part of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/BranchSandwichDivisors/BranchIsometryProofs/Transfer.lean#L421-L457
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/BranchSandwichDivisors/BranchIsometryProofs/Transfer.lean#L421-L457

import Mathlib
import Definitions.hex_50.hex_4e.Def_Formalism_BranchSandwichDivisors_StatementL
import Definitions.hex_b5.hex_e2.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_TransferMean
import Definitions.hex_ba.hex_2e.Def_Formalism_MeanHeightDescent_AverageDegreeBounds_GoodBadCut
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_07.hex_41.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Transfer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
open scoped Matrix
noncomputable section
open Formalism Formalism.BranchingDeterminantCap
open Formalism.HN
open PrismTransfer
open PrismTransfer

theorem Formalism.BranchingDeterminantCap.transferPart_of (hMap : MapMu) (hPow : PowMu) : TransferPart := by sorry
