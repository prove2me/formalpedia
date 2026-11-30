-- Prove2me | Theorems.hex_f4.hex_b7.Thm_Formalism_L2_SG_Count_hypB_of
-- name    : Formalism.L2.SG.Count.hypB_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:45:16.37893+00:00
-- url     : https://prove2.me/theorems/f4b748f4-90d6-54ac-bcce-9e1615a6a479
-- title:
--   Count: hyp B of
-- statement:
--   The Count construction uses the hyp B of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/ExplicitFormulaBoundHolds.lean#L46-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/ExplicitFormulaBoundHolds.lean#L46-L49

import Definitions.hex_c6.hex_49.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures
import Definitions.hex_d2.hex_7a.Def_Formalism_FlagUnipotentLattices_FinalTr
import Definitions.hex_88.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_FoldBound
import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_7d.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_RowsDef
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Theorems.hex_64.hex_61.Thm_Formalism_MainNotions_OnePlaceEstimates_GapAndSizeRange_toC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Count
open MeasureTheory NumberField
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LeviCoordinates Formalism.L2.SG

theorem Formalism.L2.SG.Count.hypB_of (B : RowsAut) {n₀ : ℕ} {A b h : ℝ} (hS : HidaSetting B.I n₀ A b B.lam B.μf B.g B.g₀ B.e)
    (hDS : ∀ v, IsDS (B.I.ε v) (B.lam v) (B.σ v)) (hw : ∀ v, IsLowUnit (B.I.ε v) (B.lam v) (B.σ v) (B.w v))
    (hG : ∀ v, Formalism.QuantumDeterminants.GapAtLeast (B.I.ε v) (B.lam v) h) : (toC B b h).HypB n₀ A := by sorry
