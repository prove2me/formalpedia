-- Prove2me | Theorems.hex_ee.hex_2f.Thm_UpperTheory_Reformulated_B_DecompositionAlmostEverywhere_decomp_AE
-- name    : UpperTheory.Reformulated.B.DecompositionAlmostEverywhere.decomp_AE
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:28:34.202137+00:00
-- url     : https://prove2.me/theorems/ee2fb257-ee02-5fcd-a24e-69bef8779c8f
-- title:
--   Decomposition Almost Everywhere: decomp AE
-- statement:
--   The Decomposition Almost Everywhere construction uses the decomp AE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/DecompositionAlmostEverywhere.lean#L13-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/DecompositionAlmostEverywhere.lean#L13-L40

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_a0.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ConjEMemHostFIff
import Definitions.hex_d3.hex_78.Def_Formalism_LocalRingCardinality_Params
import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_f6.hex_ab.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DecompositionAlmostEverywhere
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped IntermediateField Algebra TensorProduct Matrix Pointwise NumberField Topology ContDiff NNReal ENNReal Polynomial DirectSum BigOperators InnerProductSpace Manifold
attribute [local instance] Formalism.L2.Theta.IsVolMeasG._proof_2 Formalism.L2.Theta.IsVolMeasG._proof_1 Formalism.L2.Theta.IsDsig._proof_2 Formalism.L2.Theta.IsVolMeasG._proof_3

theorem UpperTheory.Reformulated.B.DecompositionAlmostEverywhere.decomp_AE :
    ∀ {D : Formalism.BasicNotions.D7},
    (↥D.host.F)[D.host.sqrtMinusD] = ⊤ →
      ∀ (z : Formalism.L2.Theta.AE D),
        ∃ (p : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF ↥D.host.F) (q : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF ↥D.host.F),
          z =
            (Algebra.algebraMap (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF ↥D.host.F) (Formalism.L2.Theta.AE D) :
                  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF ↥D.host.F → Formalism.L2.Theta.AE D)
                p +
              (Algebra.algebraMap (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF ↥D.host.F) (Formalism.L2.Theta.AE D) :
                    Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF ↥D.host.F → Formalism.L2.Theta.AE D)
                  q *
                (Formalism.L2.Theta.incA D : D.host.E → TensorProduct (↥D.host.F) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF ↥D.host.F) D.host.E)
                  D.host.sqrtMinusD := by sorry
