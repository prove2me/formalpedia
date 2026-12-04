-- Prove2me | Theorems.hex_fc.hex_5a.Thm_GlobalTheory_InertDivUniq_countP_lt_eq
-- name    : GlobalTheory.InertDivUniq.countP_lt_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:27:28.685769+00:00
-- url     : https://prove2.me/theorems/fc5a632e-4f2f-51b0-afc2-67e1424e4e9e
-- title:
--   Inert Div Uniq: count P lt eq
-- statement:
--   The Inert Div Uniq construction uses the count P lt eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CardKilledByInType.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CardKilledByInType.lean#L24-L31

import Mathlib
import Definitions.hex_43.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneSubMemIdS
import Definitions.hex_6d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardKilledByInType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.L2.Col GlobalTheory.InertNbr
open Formalism.L2.DIV (Pl kP St resS oToS idS cmpS)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.InertDivUniq

theorem GlobalTheory.InertDivUniq.countP_lt_eq (s : List ℕ) (k : ℕ) :
    s.countP (fun a => k < a) = s.count (k + 1) + s.countP (fun a => k + 1 < a) := by sorry
