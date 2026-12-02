-- Prove2me | Theorems.hex_ec.hex_5c.Thm_Formalism_L2_GlobalTheoryTheory_Loss_windows_ev
-- name    : Formalism.L2.GlobalTheoryTheory.Loss.windows_ev
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:08:27.11794+00:00
-- url     : https://prove2.me/theorems/ec5c4649-be09-504d-894b-2de084a4fadd
-- title:
--   Loss: windows ev
-- statement:
--   The Loss construction uses the windows ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PowFourLtCeilThresholdPrime.lean#L1555-L1595
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PowFourLtCeilThresholdPrime.lean#L1555-L1595

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
variable {eps : ℝ} (Fm : FamP eps)

theorem Formalism.L2.GlobalTheoryTheory.Loss.windows_ev (C Cb Cord : ℝ) (hCord : 0 ≤ Cord) (δ : ℝ → ℝ) (hδ : Filter.Tendsto δ Filter.atTop (nhds 0)) :
    ∃ e K x0 : ℝ, ∀ x ≥ x0, Fm.x1 < x ∧ 3 ≤ x ∧ ∀ i0 : Fm.Ix x,
      Windows (par Fm x i0 C ((Fm.L x i0).sc.b ^ δ x) Cb Cord) e K ∧
      (Fm.L x i0).sc.p0 (Fm.D x i0).R.k ≤ (Fm.L x i0).sc.X' := by sorry
