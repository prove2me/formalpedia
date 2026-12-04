-- Prove2me | Theorems.hex_dd.hex_c3.Thm_Formalism_L2_twGood_of_tied_gen
-- name    : Formalism.L2.twGood_of_tied_gen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:59:39.851102+00:00
-- url     : https://prove2.me/theorems/ddc312eb-27fe-5940-b0af-623a3907e7c4
-- title:
--   L2: tw Good of tied gen
-- statement:
--   The L2 construction uses the tw Good of tied gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/Choice.lean#L478-L494
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/Choice.lean#L478-L494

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

theorem Formalism.L2.twGood_of_tied_gen {eps : ℝ} (Fm : FamP eps) (I : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TwIn (Fm.D x i))
    (x0 : ℝ) (h : ∀ x ≥ x0, ∀ (hx : Fm.x1 < x) (i : Fm.Ix x),
      (I x hx i).E = twE Fm x hx i ∧
      NChoiceTied (Fm.D x i) (Fm.ex x hx i).nch (I x hx i) (avDesign (Fm.D x i)) ∧
      Formalism.MainNotions.IntegralHeckeEveryConjugate (Fm.D x i) (BlochKatoReduction.bk0 (Fm.D x i)) (I x hx i).E (I x hx i).N0 ∧
      ∀ w, TwistedAt (Fm.D x i) w →
        (Fm.D x i).ntw.NonzeroIndexPlace ((Fm.ex x hx i).nch.twI w) ∧
        BlochKatoReduction.Gen.SetHyp (BlochKatoReduction.bk0 (Fm.D x i)) ((Fm.ex x hx i).nch.twI w) ∧ (I x hx i).Ok ((Fm.ex x hx i).nch.twI w)) :
    TwGood Fm := by sorry
