-- Prove2me | Theorems.hex_de.hex_a7.Thm_GlobalTheory_T_admissible_J_of_params
-- name    : GlobalTheory.T.admissible_J_of_params
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:03:03.494554+00:00
-- url     : https://prove2.me/theorems/dea73ce0-1dcf-505a-a99a-8e155824964d
-- title:
--   T: admissible J of params
-- statement:
--   The T construction uses the admissible J of params property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleJOfParamsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleJOfParamsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_97.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleJOfParams
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_e2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JumpDictCrysAtOfWeights
import Definitions.hex_70.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleJOfParamsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.IndefiniteRowSideFullHecke.JumpDictionary
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.admissible_J_of_params : ∀ (D : D7) (L : SizeData₂ D), SumRepresentations.tie0 D → SumRepresentations.adm1 D → SumRepresentations.adm2 D → SumRepresentations.adm5 D → WeightParam D → BlockCharParam D → AdmissibleParameterJ.AdmPar L → AdmissibleParameterJ.AdmJ L := by sorry
