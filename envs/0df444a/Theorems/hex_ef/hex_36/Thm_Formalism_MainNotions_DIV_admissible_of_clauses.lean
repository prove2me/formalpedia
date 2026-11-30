-- Prove2me | Theorems.hex_ef.hex_36.Thm_Formalism_MainNotions_DIV_admissible_of_clauses
-- name    : Formalism.MainNotions.DIV.admissible_of_clauses
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:50:26.234149+00:00
-- url     : https://prove2.me/theorems/ef364ae6-62d4-5735-9f9c-902ea951c584
-- title:
--   DIV: admissible of clauses
-- statement:
--   The DIV construction uses the admissible of clauses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/FreeFamilyOfLeavesAndAdmissible.lean#L809-L814
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/FreeFamilyOfLeavesAndAdmissible.lean#L809-L814

import Mathlib
import Definitions.hex_26.hex_14.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ParahoricIdxZ
import Definitions.hex_5b.hex_e3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DatumConjInv
import Definitions.hex_b6.hex_5a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DatumBlockEigen
import Definitions.hex_48.hex_3a.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_LemmaU
import Definitions.hex_88.hex_a6.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_UMultOne
import Definitions.hex_d3.hex_ec.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_FamilyAuxiliaryPrimeSize
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_cc.hex_31.Def_Formalism_SharpRestriction_Divisibility_KudlaSiegelWeil
import Definitions.hex_07.hex_2e.Def_Formalism_SharpRestriction_Divisibility_CanonicalTranslateJets
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_14.hex_c9.Def_Formalism_SharpRestriction_Divisibility_GoodPartEigenspaceKernelSplitting
import Definitions.hex_82.hex_ea.Def_Formalism_DoubleCosetMeasures_StatementV
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_7a.hex_d4.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_FreeFamilyOfLeavesAndAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions Formalism.BasicNotions.TH MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.DIV.admissible_of_clauses {D : D7} (T : ThetaX D) (A : ProvA) (G : Formalism.MainNotions.product_first_zeroth_parts.Th22 D)
    (h1 : Formalism.MainNotions.SchurIrreducible.ArchimedeanRallisFirst A) (h2 : Formalism.MainNotions.SchurIrreducible.ArchimedeanRallisSecond A) (h3 : Formalism.MainNotions.SchurIrreducible.ArchimedeanRallisUpDownLine A)
    (h4 : Formalism.MainNotions.SchurIrreducible.ArchimedeanRallisFourth A) (h5 : Formalism.MainNotions.SchurIrreducible.ArchimedeanRallisFifth A)
    (a1 : Formalism.MainNotions.ZetaProductPairs.adm1) (a2 : Formalism.MainNotions.ZetaProductPairs.adm2 T) (a3 : Formalism.MainNotions.ZetaProductPairs.adm3) (a5 : Formalism.MainNotions.ZetaProductPairs.adm5 D)
    (a6 : Formalism.MainNotions.ZetaProductPairs.adm6 G) (a7 : Formalism.MainNotions.ZetaProductPairs.adm7) (a8g : Formalism.MainNotions.ZetaProductPairs.ThetaCuspidalChain T) : Formalism.MainNotions.ZetaProductPairs.admitted T A G := by sorry
