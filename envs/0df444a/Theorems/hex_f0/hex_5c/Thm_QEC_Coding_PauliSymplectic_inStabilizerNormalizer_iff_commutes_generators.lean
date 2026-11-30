-- Prove2me | Theorems.hex_f0.hex_5c.Thm_QEC_Coding_PauliSymplectic_inStabilizerNormalizer_iff_commutes_generators
-- name    : QEC.Coding.PauliSymplectic.inStabilizerNormalizer_iff_commutes_generators
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T12:20:47.603065+00:00
-- url     : https://prove2.me/theorems/f05c8a79-ba5c-4c1e-9fe8-0a8c3f5d2d9c
-- title:
--   Pauli Symplectic: in Stabilizer Normalizer iff commutes generators
-- statement:
--   It suffices to test normalizer membership on the selected generators.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/PauliSemantics.lean#L1441-L1452
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/PauliSemantics.lean#L1441-L1452

import Definitions.hex_66.hex_c4.Def_QEC_Coding_Core_Definitions
import Definitions.hex_f9.hex_60.Def_QEC_Semantics_ErrorCorrection_CodeSupport
import Definitions.hex_8d.hex_6e.Def_QEC_Semantics_ErrorCorrection_KLRecovery
import Definitions.hex_67.hex_d7.Def_QEC_Semantics_Channels_Kraus
import Definitions.hex_f9.hex_e0.Def_QEC_Semantics_Channels_KrausKnillLaflamme
import Definitions.hex_e1.hex_45.Def_QEC_Semantics_Core_Qubit
import Definitions.hex_f9.hex_59.Def_QEC_Coding_Stabilizer_PauliSemantics
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Coding
open Classical
open scoped BigOperators
universe u w
open QEC.Coding.PauliSymplectic
variable {ι : Type u} [Fintype ι]
variable [DecidableEq ι]
omit [DecidableEq ι]

theorem QEC.Coding.PauliSymplectic.inStabilizerNormalizer_iff_commutes_generators
    {κ : Type w} [Fintype κ] (generators : κ → Binary ι) (E : Binary ι) :
    InStabilizerNormalizer generators E ↔ ∀ j, Commutes E (generators j) := by sorry
