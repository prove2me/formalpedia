-- Prove2me | Theorems.hex_fe.hex_3a.Thm_Formalism_ELL_MultiplicativeWeight_W_E
-- name    : Formalism.ELL.MultiplicativeWeight.W_E
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:18:09.557913+00:00
-- url     : https://prove2.me/theorems/fe3ad85a-a4f8-4502-a228-4e2e128e4883
-- title:
--   Multiplicative Weight: W E
-- statement:
--   The Multiplicative Weight construction uses the W E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EllipticTorsion/EllipticTorsionProofs/CompExp.lean#L45-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EllipticTorsion/EllipticTorsionProofs/CompExp.lean#L45-L56

import Mathlib
import Definitions.hex_f6.hex_78.Def_Formalism_EllipticTorsion_CompExpWeight
import Definitions.hex_4d.hex_e6.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_CompExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries IsUltrametricDist
universe u
open Formalism Formalism.ELL Formalism.ELL.MultiplicativeWeight
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {σ : Type} (c : ℝ)
variable {c}

theorem Formalism.ELL.MultiplicativeWeight.W_E (E : PowerSeries K) (hE : constantCoeff E = 0)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖coeff n E‖ ≤ c ^ (1 - (n : ℤ))) (hc : 0 < c) (i : σ) :
    W c 1 (E.subst (MvPowerSeries.X i : MvPowerSeries σ K)) := by sorry
