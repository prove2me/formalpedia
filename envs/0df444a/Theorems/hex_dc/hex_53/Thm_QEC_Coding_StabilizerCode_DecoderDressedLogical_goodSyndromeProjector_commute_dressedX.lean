-- Prove2me | Theorems.hex_dc.hex_53.Thm_QEC_Coding_StabilizerCode_DecoderDressedLogical_goodSyndromeProjector_commute_dressedX
-- name    : QEC.Coding.StabilizerCode.DecoderDressedLogical.goodSyndromeProjector_commute_dressedX
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T10:18:20.44871+00:00
-- url     : https://prove2.me/theorems/dc53880a-660b-4294-b49c-5d5e60647eb9
-- title:
--   Decoder Dressed Logical: good Syndrome Projector commute dressed X
-- statement:
--   The good projector commutes with the dressed logical `X`.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/GoodSyndromeProtectedSector.lean#L354-L358
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/GoodSyndromeProtectedSector.lean#L354-L358

import Definitions.hex_a5.hex_0c.Def_QEC_Coding_Stabilizer_DecoderDressedLogical
import Definitions.hex_47.hex_6e.Def_QEC_Coding_Stabilizer_GoodSyndromeProtectedSector
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Coding
open QEC.Coding.StabilizerCode
open PauliSymplectic
open Semantics
open scoped BigOperators
universe u v
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {κ : Type v} [Fintype κ] [DecidableEq κ]
open QEC.Coding.StabilizerCode.DecoderDressedLogical
variable {H : LocalStabilizerHamiltonian (ι := ι) (κ := κ)}

theorem QEC.Coding.StabilizerCode.DecoderDressedLogical.goodSyndromeProjector_commute_dressedX
    (D : DecoderDressedLogical H) (elementaryErrors : Finset (Binary ι)) :
    Commute (D.goodSyndromeProjector elementaryErrors) D.dressedX := by sorry
