-- Prove2me | Theorems.hex_ef.hex_96.Thm_QEC_Distillation_OneQubitMagic_tProjector_isSymmetricProjection
-- name    : QEC.Distillation.OneQubitMagic.tProjector_isSymmetricProjection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T12:07:35.646907+00:00
-- url     : https://prove2.me/theorems/ef96a88f-9454-46ca-8fe9-dd2897c3c11d
-- title:
--   One Qubit Magic: t Projector is Symmetric Projection
-- statement:
--   The One Qubit Magic construction uses the t Projector is Symmetric Projection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/Universality/OneQubitMagicState.lean#L752-L756
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/Universality/OneQubitMagicState.lean#L752-L756

import Definitions.hex_fa.hex_4b.Def_QEC_Distillation_Universality_OneQubitClifford
import Definitions.hex_a9.hex_c5.Def_QEC_Distillation_Universality_OneQubitMagicState
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.OneQubitMagic
open Semantics Semantics.Qubit

theorem QEC.Distillation.OneQubitMagic.tProjector_isSymmetricProjection (d : TDirection) :
    (tProjector d).IsSymmetricProjection := by sorry
