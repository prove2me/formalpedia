-- Prove2me | Theorems.hex_f6.hex_08.Thm_Formalism_L2_twInRec_ok_iff_fullRk
-- name    : Formalism.L2.twInRec_ok_iff_fullRk
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:59:36.188775+00:00
-- url     : https://prove2.me/theorems/f608ba72-e62f-5a0d-8ce1-2c687705417e
-- title:
--   L2: tw In Rec ok iff full Rk
-- statement:
--   The L2 construction uses the tw In Rec ok iff full Rk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/Choice.lean#L636-L639
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/Choice.lean#L636-L639

import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
import Definitions.hex_5c.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsGoodPlacesEveryConjugate
import Definitions.hex_b1.hex_91.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_Choice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open Formalism Formalism.L2
variable {D : D7} {C : NChoice D} {I : TwIn D} {Av : TwAv D}
variable (D : D7)

theorem Formalism.L2.twInRec_ok_iff_fullRk (T : ThData D) (h7 : IntegralHeckeForms.adm7 D (twEOf T)) (N0 : D.ntw.Tw → ℕ) (i : D.ntw.Tw)
    (hi : D.ntw.NonzeroIndexPlace i) :
    (twInRec D T N0).Ok i ↔ ∀ j ∈ Finset.Icc 1 D.R.m, ∀ b : Bool,
      IntegralHeckeForms.FullRk D.nexp (twEOf T) i j b (IntegralHeckeForms.SgJ D.nexp (twEOf T) i j b) := by sorry
