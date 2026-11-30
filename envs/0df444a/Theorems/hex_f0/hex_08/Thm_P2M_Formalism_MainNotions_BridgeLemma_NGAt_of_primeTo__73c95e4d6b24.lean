-- Prove2me | Theorems.hex_f0.hex_08.Thm_P2M_Formalism_MainNotions_BridgeLemma_NGAt_of_primeTo__73c95e4d6b24
-- name    : P2M_Formalism_MainNotions_BridgeLemma_NGAt_of_primeTo__73c95e4d6b24
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:57:41.347801+00:00
-- url     : https://prove2.me/theorems/f0083dc0-ac97-5ee0-8ea6-5219aa6f4414
-- title:
--   P2 M Formalism Main Notions Bridge Lemma NGAt of prime To  73c95e4d6b24: P2 M Formalism Main Notions Bridge Lemma NGAt of prime To  73c95e4d6b24
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma NGAt of prime To  73c95e4d6b24 construction uses the P2 M Formalism Main Notions Bridge Lemma NGAt of prime To  73c95e4d6b24 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/NormAdditiveCharacterTypePrimeEqOne.lean#L1055-L1056
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/NormAdditiveCharacterTypePrimeEqOne.lean#L1055-L1056

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_c5.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ProductLValuesPolynomialBound
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ}
variable (Fr : FrameD H r)
variable {P : FPair H r}

theorem P2M_Formalism_MainNotions_BridgeLemma_NGAt_of_primeTo__73c95e4d6b24 (hOK : M.OK) (k : ℕ) (C : ℝ) (hP : P.PrimeTo) (hE : ∀ R : Reps P, NGEqStep' P R) :
    NGAt k P C := by sorry

alias «Formalism».«MainNotions».«BridgeLemma».«NGAt_of_primeTo'» := P2M_Formalism_MainNotions_BridgeLemma_NGAt_of_primeTo__73c95e4d6b24
