-- Prove2me | Theorems.hex_f8.hex_12.Thm_Formalism_L2_PairingIndexBounds_Eq_SqG_eqP_gen
-- name    : Formalism.L2.PairingIndexBounds.Eq.SqG.eqP_gen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:33:43.496066+00:00
-- url     : https://prove2.me/theorems/f812cd69-c7e9-50c1-8f98-4d7c503ce13b
-- title:
--   Sq G: eq P gen
-- statement:
--   The Sq G construction uses the eq P gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/SplitPairOfGen.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/SplitPairOfGen.lean#L14-L17

import Definitions.hex_75.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SquareSplitPairs_EqPOfPair
import Definitions.hex_fb.hex_c2.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SplitPairGen
import Definitions.hex_80.hex_45.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SplitPairOfGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.SqG

theorem Formalism.L2.PairingIndexBounds.Eq.SqG.eqP_gen {D : Formalism.BasicNotions.D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Formalism.L2.Ker.Base D cc δ)
    (hcc : Formalism.MainNotions.TaylorLogMetric.IsCurveIdeal D cc) (hδ : Formalism.MainNotions.TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) (hδ0 : δ ≠ 0) (hS : B.StdOK)
    (χ : Formalism.MainNotions.TaylorLogMetric.IdE D → ℂ) (hχ : Formalism.MainNotions.TaylorLogMetric.IsChi D χ) (hG : SplitPairGen) : B.EqP χ := by sorry
