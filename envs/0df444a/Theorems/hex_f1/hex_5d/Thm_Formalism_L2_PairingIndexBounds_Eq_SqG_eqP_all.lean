-- Prove2me | Theorems.hex_f1.hex_5d.Thm_Formalism_L2_PairingIndexBounds_Eq_SqG_eqP_all
-- name    : Formalism.L2.PairingIndexBounds.Eq.SqG.eqP_all
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T04:42:01.473477+00:00
-- url     : https://prove2.me/theorems/f15d155f-fe26-580e-b583-8aee57425b02
-- title:
--   Sq G: eq P all
-- statement:
--   The Sq G construction uses the eq P all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/EqPAll.lean#L6-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/EqPAll.lean#L6-L14

import Definitions.hex_80.hex_45.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SplitPairOfGen
import Definitions.hex_63.hex_55.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_MemLamOfIff
import Definitions.hex_52.hex_2b.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_EqPAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.SqG

theorem Formalism.L2.PairingIndexBounds.Eq.SqG.eqP_all {D : Formalism.BasicNotions.D7} {cc : Ideal (NumberField.RingOfIntegers D.host.K)} {δ : ℂ}
    (B : Formalism.L2.Ker.Base D cc δ) (hcc : Formalism.MainNotions.TaylorLogMetric.IsCurveIdeal D cc) (hδ : Formalism.MainNotions.TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ)
    (hS : B.StdOK) (χ : Formalism.MainNotions.TaylorLogMetric.IdE D → ℂ) (hχ : Formalism.MainNotions.TaylorLogMetric.IsChi D χ) (hP : SplitPairGen) : B.EqP χ := by sorry
