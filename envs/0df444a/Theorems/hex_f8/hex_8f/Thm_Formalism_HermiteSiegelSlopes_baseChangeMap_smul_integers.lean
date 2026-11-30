-- Prove2me | Theorems.hex_f8.hex_8f.Thm_Formalism_HermiteSiegelSlopes_baseChangeMap_smul_integers
-- name    : Formalism.HermiteSiegelSlopes.baseChangeMap_smul_integers
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:57:32.0998+00:00
-- url     : https://prove2.me/theorems/f88f4226-7efc-48c4-b05d-0684cb20060c
-- title:
--   Hermite Siegel Slopes: base Change Map smul integers
-- statement:
--   The Hermite Siegel Slopes construction uses the base Change Map smul integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MonomialMeanResidues/MonomialMeanProofs/SpanEqTopAndRankOfLinearIndependent.lean#L361-L366
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MonomialMeanResidues/MonomialMeanProofs/SpanEqTopAndRankOfLinearIndependent.lean#L361-L366

import Definitions.hex_74.hex_d4.Def_Formalism_MonomialMeanResidues_FilteredDegree
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_3a.hex_1f.Def_Formalism_MonomialMeanResidues_MonomialMeanProofs_SpanEqTopAndRankOfLinearIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField Finset
noncomputable section
open Formalism Formalism.HermiteSiegelSlopes
open Formalism.HN
open scoped nonZeroDivisors
open IsDedekindDomain
variable {F E ι : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem Formalism.HermiteSiegelSlopes.baseChangeMap_smul_integers (r : 𝓞 F) (x : ι → F) :
    bcMap (E := E) (r • x) = (algebraMap (𝓞 F) (𝓞 E) r) • bcMap x := by sorry
