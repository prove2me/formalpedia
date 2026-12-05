-- Prove2me | Definitions.hex_4d.hex_12.Def_CapacityGap_Contact
-- name    : CapacityGap_Contact
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:54:27.128003+00:00
-- url     : https://prove2.me/theorems/4d12ece6-a2f7-5211-9f44-860d7605f483
-- title:
--   The point at which the two individual moment bounds meet the Bell rate
-- statement:
--   The point at which the two individual moment bounds meet the Bell rate.
--
--   The normalized Bernoulli divergence in nats.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/Contact.lean

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! The point at which the two individual moment bounds meet the Bell rate. -/
namespace Nonadditivity.Contact

/-- The normalized Bernoulli divergence in nats. -/
noncomputable def binaryKL (v w : ℝ) : ℝ :=
  v * Real.log (v / w) + (1-v) * Real.log ((1-v)/(1-w))





end Nonadditivity.Contact


