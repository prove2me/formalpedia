-- Prove2me | Theorems.hex_fc.hex_ce.Thm_MazurTransfer_order49_recurrence1_inner2_ExceptionalTerm2_row_band_recurrence1ExceptionalTerm2Band14_eq
-- name    : MazurTransfer.order49_recurrence1_inner2_ExceptionalTerm2_row_band_recurrence1ExceptionalTerm2Band14_eq
-- status  : Proved
-- author  : @Vas
-- created : 2026-10-07T10:14:45.464897+00:00
-- url     : https://prove2.me/theorems/fcce0aa9-a093-4ca0-9dd3-b1a0d98c0740
-- title:
--   First recurrence ExceptionalTerm2: recurrence1ExceptionalTerm2Band14 eq
-- statement:
--   Let $U_i,V_i\in\mathbb{Q}[t]$ be the two original row or band polynomials specified in the formal statement for ExceptionalTerm2 in the first order-49 pseudo-division recurrence. Establish the unconditional identity
--   \[U_i=V_i.\]
--   This identity supplies one exact original row or band in the product certificate and preserves every original coefficient.
-- source:
--   User MazurTheorem WIP54d43d8dda8a6fcf069cc02a815f850d762c5c0c; exact original _private.MazurTorsion.Kubert.OrderSevenBacktrackingResultantRecurrence1ExceptionalTerm2.0.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Band14_eq. The original normalized identity timed out after300s; its original row and band kernel dependencies now select smaller closed proof contracts. Exact complete original Lean AST signature and proof-command ranges are retained, with checked resolved-reference changes only. Newly exported pure helper values are independently kernel-reflexivity compared against actual original constants. No proof is included in that data package. Apache-2.0 attribution is preserved. Named downstream consumers: normalized coefficient 2 exact certificate, first-recurrence certificate, bounded-resultant nonvanishing and full every-curve order49 exclusion.

import Definitions.hex_6c.hex_4a.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm2ExactRowBandDataPart0
import Definitions.hex_f5.hex_af.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm2ExactRowBandDataPart1
import Definitions.hex_a6.hex_ce.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm2ExactRowBandDataPart2
import Definitions.hex_f5.hex_0e.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm2ExactRowBandDataPart3
import Definitions.hex_01.hex_41.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm2ExactRowBandDataPart4
import Definitions.hex_2a.hex_01.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm2ExactRowBandDataPart5
import Definitions.hex_0f.hex_1d.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm2ExactRowBandDataPart6
import Definitions.hex_e3.hex_ce.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm2ExactRowBandDataPart7
import Definitions.hex_10.hex_13.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm2ExactRowBandDataPart8
import Definitions.hex_48.hex_99.Def_MazurTransfer_Order49Recurrence1Inner2ExactHelperDataPart3
import Definitions.hex_4e.hex_88.Def_MazurTransfer_Order49ResultantRecurrenceData0
open Polynomial

theorem MazurTransfer.order49_recurrence1_inner2_ExceptionalTerm2_row_band_recurrence1ExceptionalTerm2Band14_eq :
    MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Band14 = MazurTransfer.Order49Recurrence1Inner2ExactHelperData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Block14 := by sorry
