-- Prove2me | Theorems.hex_ea.hex_4d.Thm_Formalism_L2_PairingIndexBounds_Eq_J_sum_putL
-- name    : Formalism.L2.PairingIndexBounds.Eq.J.sum_putL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:32:03.645135+00:00
-- url     : https://prove2.me/theorems/ea4da3ad-dfcb-525e-836b-caa21179f031
-- title:
--   J: sum put L
-- statement:
--   The J construction uses the sum put L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/IntegralSquareRoots/ZeroInjectionMemFourthPower.lean#L84-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/IntegralSquareRoots/ZeroInjectionMemFourthPower.lean#L84-L93

import Definitions.hex_b6.hex_95.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_LineOfSpans
import Definitions.hex_d4.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_FinitelyGeneratedModPow
import Definitions.hex_8e.hex_48.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_ZeroInjectionMemFourthPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.J
open Formalism.MainNotions Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Eq
variable {n : Type} [Fintype n]

theorem Formalism.L2.PairingIndexBounds.Eq.J.sum_putL (N N' : ℕ) (z : n → Fin N' → Fin N → ℂ) :
    z = ∑ k : Fin N' × Fin N, putL n N N' k (fun τ => z τ k.1 k.2) := by sorry
