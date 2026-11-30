-- Prove2me | Theorems.hex_fc.hex_6b.Thm_Formalism_HF_P_apld_tsum_residueClass_eq
-- name    : Formalism.HF.P.apld_tsum_residueClass_eq
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:23:50.095021+00:00
-- url     : https://prove2.me/theorems/fc6bbee4-6cd2-49c3-95fc-e6d076df4915
-- title:
--   P: apld tsum residue Class eq
-- statement:
--   The P construction uses the apld tsum residue Class eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DirichletDensity/DirichletDensityProofs/APLogDensity.lean#L20-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DirichletDensity/DirichletDensityProofs/APLogDensity.lean#L20-L37

import Mathlib
import Definitions.hex_54.hex_0f.Def_Formalism_DirichletDensity_Statement
import Definitions.hex_51.hex_0c.Def_Formalism_DirichletDensity_DirichletDensityProofs_APLogDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt Complex LSeries
noncomputable section
open Formalism Formalism.HF Formalism.HF.P
variable {q : ℕ} [NeZero q] {a : ZMod q}

theorem Formalism.HF.P.apld_tsum_residueClass_eq (ha : IsUnit a) {x : ℝ} (hx : 1 < x) :
    ∑' n, residueClass a n / (n : ℝ) ^ x =
      (LFunctionResidueClassAux a x).re + (q.totient : ℝ)⁻¹ / (x - 1) := by sorry
