-- Prove2me | Theorems.hex_db.hex_67.Thm_QEC_Distillation_Triorthogonal_BinaryRowFamily_wordTriplePairing_add_left
-- name    : QEC.Distillation.Triorthogonal.BinaryRowFamily.wordTriplePairing_add_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T12:32:20.354531+00:00
-- url     : https://prove2.me/theorems/db67fb2f-45e4-45f0-aec0-be616e18fee7
-- title:
--   Binary Row Family: word Triple Pairing add left
-- statement:
--   The Binary Row Family construction uses the word Triple Pairing add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/Triorthogonal/Transversal.lean#L1045-L1049
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/Triorthogonal/Transversal.lean#L1045-L1049

import Definitions.hex_55.hex_67.Def_QEC_Distillation_Triorthogonal_CSS
import Definitions.hex_2a.hex_e3.Def_QEC_Distillation_Triorthogonal_Transversal
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.Triorthogonal
open Semantics
open Coding
open Coding.PauliSymplectic
open scoped BigOperators
attribute [local instance 100] Fintype.ofFinite
universe u
variable {Index : Type u} [Fintype Index] [DecidableEq Index]
universe uO uE uC
open QEC.Distillation.Triorthogonal.BinaryRowFamily
variable {OddRow : Type uO} {EvenRow : Type uE} {Col : Type uC}
variable [Fintype OddRow] [Fintype EvenRow] [Fintype Col]
variable [DecidableEq OddRow] [DecidableEq EvenRow] [DecidableEq Col]

theorem QEC.Distillation.Triorthogonal.BinaryRowFamily.wordTriplePairing_add_left (x x' y z : Word (ZMod 2) Col) :
    wordTriplePairing (x + x') y z =
      wordTriplePairing x y z + wordTriplePairing x' y z := by sorry
