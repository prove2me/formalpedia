-- Prove2me | Definitions.hex_4a.hex_42.Def_CapacityGap_SMFiniteOmittedLaw
-- name    : CapacityGap_SMFiniteOmittedLaw
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:57:56.371693+00:00
-- url     : https://prove2.me/theorems/4a42606d-b506-5e97-9cb6-84bec1edfd0a
-- title:
--   Law of a mask and an omitted coordinate
-- statement:
--   Law of a mask and an omitted coordinate.
--
--   Sampling a Bernoulli mask and a uniform coordinate, conditional on that coordinate being omitted. Retained pairs have zero probability.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMFiniteOmittedLaw.lean

import Definitions.hex_de.hex_0f.Def_CapacityGap_Tilt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Law of a mask and an omitted coordinate. -/
noncomputable section
namespace Nonadditivity.SMFiniteBin

/-- Sampling a Bernoulli mask and a uniform coordinate, conditional on that
coordinate being omitted. Retained pairs have zero probability. -/
def omittedWeight {m : ℕ} (l : ℝ) (j : (Fin m → Bool) × Fin m) : ℝ :=
  (if j.1 j.2 then 0 else Tilt.maskMass l j.1) / ((m:ℝ)*(1-l))

end Nonadditivity.SMFiniteBin


