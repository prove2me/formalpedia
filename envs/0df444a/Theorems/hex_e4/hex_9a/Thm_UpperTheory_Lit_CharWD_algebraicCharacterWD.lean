-- Prove2me | Theorems.hex_e4.hex_9a.Thm_UpperTheory_Lit_CharWD_algebraicCharacterWD
-- name    : UpperTheory.Lit.CharWD.algebraicCharacterWD
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T14:50:07.60027+00:00
-- url     : https://prove2.me/theorems/e49af37d-1b80-5c75-ba60-d10ef8ef1b31
-- title:
--   Char WD: algebraic Character WD
-- statement:
--   The Char WD construction uses the algebraic Character WD property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/AlgebraicCharacters/AlgebraicCharacterWD.lean#L9-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/AlgebraicCharacters/AlgebraicCharacterWD.lean#L9-L33

import Definitions.hex_34.hex_3b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_AlgebraicCharacters_EmbOrbit
import Definitions.hex_2e.hex_90.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_AlgebraicCharacters_ContinuousRankOneRep
import Definitions.hex_4a.hex_ba.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_AlgebraicCharacters_ChIndep
import Definitions.hex_e7.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LaHecke
import Definitions.hex_da.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharLocalComponentExistsUniqueUnitary
import Definitions.hex_13.hex_6f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_AlgebraicCharacters_AlgebraicCharacterWD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.Lit.CharWD GlobalTheory.Published
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.WeilDeligne GlobalTheory.GalOfCusp GlobalTheory.HeckeGal GlobalTheory.LocLanglands UpperTheory.V.W

theorem UpperTheory.Lit.CharWD.algebraicCharacterWD :
    GlobalArtinReciprocity → HeckeLAdicCharacterDeRham → DeRhamPotSemistable → AlgebraicCharacterWD := by sorry
