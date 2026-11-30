-- Prove2me | Theorems.hex_db.hex_d5.Thm_Formalism_ELL_EulerSeries_coeff_log_succ_mul
-- name    : Formalism.ELL.EulerSeries.coeff_log_succ_mul
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:09:14.354795+00:00
-- url     : https://prove2.me/theorems/dbd562e2-b54e-4d1d-9243-e63509643278
-- title:
--   Euler Series: coeff log succ mul
-- statement:
--   The Euler Series construction uses the coeff log succ mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EllipticTorsion/EllipticTorsionProofs/ConstantCoeffLogOnePlus.lean#L108-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EllipticTorsion/EllipticTorsionProofs/ConstantCoeffLogOnePlus.lean#L108-L114

import Definitions.hex_b6.hex_ff.Def_Formalism_EllipticTorsion_Statement
import Definitions.hex_85.hex_1a.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_ConstantCoeffLogOnePlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ELL Formalism.ELL.EulerSeries
open Formalism.G Formalism.ELL
variable {K : Type*} [NormedField K] [CharZero K] {σ : Type} [DecidableEq σ]

theorem Formalism.ELL.EulerSeries.coeff_log_succ_mul (k : ℕ) :
    PowerSeries.coeff (k + 1) (PowerSeries.log K) * ((k + 1 : ℕ) : K) = (-1) ^ k := by sorry
