-- Prove2me | Theorems.hex_f7.hex_bc.Thm_UpperTheory_order_codim_one_finite_map
-- name    : UpperTheory.order_codim_one_finite_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T18:45:03.741992+00:00
-- url     : https://prove2.me/theorems/f7bcbd2c-cd66-5076-8fc2-742ae8c3a883
-- title:
--   Upper Theory: order codim one finite map
-- statement:
--   The Upper Theory construction uses the order codim one finite map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/OrderCodimOneFiniteMap.lean#L37-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/OrderCodimOneFiniteMap.lean#L37-L73

import Mathlib
import Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount
import Definitions.hex_55.hex_71.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringDominatingSubring
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_2e.hex_b7.Def_Development_AutomorphicArithmetic_DivisorFrames_ValuationRingOfFiniteDominating
import Definitions.hex_cf.hex_77.Def_Development_AutomorphicArithmetic_DivisorFrames_OrderEqValuationCodimOne
import Definitions.hex_90.hex_96.Def_Development_AutomorphicArithmetic_DivisorFrames_ResidueDegreeEqValuationDegree
import Definitions.hex_65.hex_83.Def_Development_AutomorphicArithmetic_DivisorFrames_OrderCodimOneFiniteMap
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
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

theorem UpperTheory.order_codim_one_finite_map :
    ∀ (X X' : Scheme.{0}) [IsIntegral X] [IsIntegral X'] [IsLocallyNoetherian X] [IsLocallyNoetherian X'] [GlobalTheory.IsNormalScheme X] [GlobalTheory.IsNormalScheme X'] [X.IsSeparated] [CharZero X.functionField] (O : Type) [CommRing O] (s : X' ⟶ Spec (.of O)) [IsProper s] (g : X' ⟶ X) (hg : g (genericPoint X') ⤳ genericPoint X), (SmallSec.fnMap g hg).Finite → ∀ (η : X) (W : ValuationSubring X.functionField), Order.coheight η = 1 → DominatesStalk W η → ∀ x : X'.functionField, (∑ᶠ ζ : X', if g ζ = η then Scheme.ord x ζ * (g.residueDegree ζ : ℤ) else 0) = ∑ᶠ V : ValuationSubring X'.functionField, if V.comap (SmallSec.fnMap g hg) = W ∧ ∀ o : O, toFunctionField s o ∈ V then vord V x * (vdeg (SmallSec.fnMap g hg) V : ℤ) else 0 := by sorry
