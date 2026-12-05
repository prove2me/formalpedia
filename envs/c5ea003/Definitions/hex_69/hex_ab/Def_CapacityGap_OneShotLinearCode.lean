-- Prove2me | Definitions.hex_69.hex_ab.Def_CapacityGap_OneShotLinearCode
-- name    : CapacityGap_OneShotLinearCode
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:54:29.248242+00:00
-- url     : https://prove2.me/theorems/69ab6ed1-d99e-5c8e-86ab-a3c4cfe0ff45
-- title:
--   Finite linear codes for additive noise whose compatible set is
-- statement:
--   Finite linear codes for additive noise whose compatible set is
--   announced to the receiver. Translation invariance gives a maximal-error
--   bound for a single matrix chosen by averaging.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/OneShotLinearCode.lean

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Finite linear codes for additive noise whose compatible set is
announced to the receiver. Translation invariance gives a maximal-error
bound for a single matrix chosen by averaging. -/

noncomputable section
open scoped BigOperators Matrix
namespace Nonadditivity.OneShot

abbrev Word (p m : ℕ) := Fin m → ZMod p


variable {p m j : ℕ} [Fact p.Prime]

































end Nonadditivity.OneShot


