-- Prove2me | Theorems.hex_ef.hex_9f.Thm_Formalism_L2_GlobalTheoryTheory_Loss_ask_at__ef9f32
-- name    : Formalism.L2.GlobalTheoryTheory.Loss.ask_at
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:07:56.339047+00:00
-- url     : https://prove2.me/theorems/ef9f32d3-9cc1-593f-9b50-0a794360f179
-- title:
--   Loss: ask at
-- statement:
--   The Loss construction uses the ask at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PowFourLtCeilThresholdPrime.lean#L298-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PowFourLtCeilThresholdPrime.lean#L298-L310

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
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
variable {D : D7} {L : SizeData₂ D} (X : G.Inst D L) (K : G.Consts) (Cr C bo : ℝ)

theorem Formalism.L2.GlobalTheoryTheory.Loss.ask_at (H : PtH X K Cr) (j : ℕ) (_hj : j ∈ SizeData₂.lifts D) (t : D.host.TT) (p : ℕ) (hp : p.Prime) (_hI : InertK D p) :
    askAt ((ldAt X K C bo).Iex j (t : D.R.A).val p) ((ldAt X K C bo).at_ (t : D.R.A).val) p
      ((ldAt X K C bo).wz j (t : D.R.A).val p) = L.vonMangoldtClassSum j t p := by sorry
