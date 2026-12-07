-- Prove2me | Theorems.hex_f5.hex_90.Thm_UpperTheory_residueDegree_eq_valuation_degree
-- name    : UpperTheory.residueDegree_eq_valuation_degree
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T18:40:59.514285+00:00
-- url     : https://prove2.me/theorems/f59005c5-ab0d-5d03-a29a-5acada2aff6f
-- title:
--   Upper Theory: residue Degree eq valuation degree
-- statement:
--   The Upper Theory construction uses the residue Degree eq valuation degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ResidueDegreeEqValuationDegree.lean#L33-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ResidueDegreeEqValuationDegree.lean#L33-L46

import Mathlib
import Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount
import Definitions.hex_55.hex_71.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringDominatingSubring
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_90.hex_96.Def_Development_AutomorphicArithmetic_DivisorFrames_ResidueDegreeEqValuationDegree
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry IsLocalRing GlobalTheory GlobalTheory.ValCount GlobalTheory.TrueGeo
open scoped Classical

theorem UpperTheory.residueDegree_eq_valuation_degree :
    ∀ (X X' : Scheme.{0}) [IsIntegral X] [IsIntegral X'] (g : X' ⟶ X) (hg : g (genericPoint X') ⤳ genericPoint X) (ζ : X') (V : ValuationSubring X'.functionField), DominatesStalk V ζ → ValuationRing (X'.presheaf.stalk ζ) → ValuationRing (X.presheaf.stalk (g ζ)) → g.residueDegree ζ = vdeg (SmallSec.fnMap g hg) V := by sorry
