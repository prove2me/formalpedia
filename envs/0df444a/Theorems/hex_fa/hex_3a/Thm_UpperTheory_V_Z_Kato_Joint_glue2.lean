-- Prove2me | Theorems.hex_fa.hex_3a.Thm_UpperTheory_V_Z_Kato_Joint_glue2
-- name    : UpperTheory.V.Z.Kato.Joint.glue2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T19:00:43.838002+00:00
-- url     : https://prove2.me/theorems/fa3a5315-3e1c-5b73-9956-0e20f82ce257
-- title:
--   Joint: glue2
-- statement:
--   The Joint construction uses the glue2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/FrobeniusHodgeTateLaws/AdmissibleHeckeAlgebraOfGenerated.lean#L17-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/FrobeniusHodgeTateLaws/AdmissibleHeckeAlgebraOfGenerated.lean#L17-L230

import Definitions.hex_f9.hex_1d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_SmoothedZetaClassHodgeTateLawStatement
import Definitions.hex_0c.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_HtLawCongr
import Definitions.hex_1f.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_AdmissibleHeckeAlgebraOfGenerated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.K4
open scoped Matrix MatrixGroups
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Kato UpperTheory.V.Z.Kato.Joint

theorem UpperTheory.V.Z.Kato.Joint.glue2 : Glue2 := by sorry
