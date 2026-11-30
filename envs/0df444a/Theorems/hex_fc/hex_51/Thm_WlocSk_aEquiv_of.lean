-- Prove2me | Theorems.hex_fc.hex_51.Thm_WlocSk_aEquiv_of
-- name    : WlocSk.aEquiv_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:22:15.582258+00:00
-- url     : https://prove2.me/theorems/fc513864-d229-5365-a378-4fb8a2ad2603
-- title:
--   Wloc Sk: a Equiv of
-- statement:
--   The Wloc Sk construction uses the a Equiv of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/StarOfInv.lean#L83-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/StarOfInv.lean#L83-L197

import Definitions.hex_72.hex_cc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_Unfold
import Definitions.hex_1b.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_StarOfInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.SplitPrimeNormLemmas
open scoped InnerProductSpace ENNReal
open WlocSk

theorem WlocSk.aEquiv_of (hSG : SGrp) (hPU : PiUnit) (hSig : SigmaG) (hWR : WRightInv) (hNU : NUnimod)
    (hAI : AInt) : AEquiv := by sorry
