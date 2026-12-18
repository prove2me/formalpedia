-- Prove2me | Theorems.hex_ea.hex_d9.Thm_GlobalTheory_Dieu_ColengthDegree_map_comp
-- name    : GlobalTheory.Dieu.ColengthDegree.map_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T04:38:33.146285+00:00
-- url     : https://prove2.me/theorems/ead9cea5-fdb8-5333-9491-c9fc3979f26f
-- title:
--   Colength Degree: map comp
-- statement:
--   The Colength Degree construction uses the map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelDegreeLeDieudonneColength.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelDegreeLeDieudonneColength.lean#L29-L31

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_c6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRigidExtensionsEqHeightAndDimAddDual
import Definitions.hex_3c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittModuleLengthCompositionStatement
import Definitions.hex_be.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentKernelEqCokerOmegaMapStatement
import Definitions.hex_d9.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueKernelOrderPPowerDegreeIsogenyStatement
import Definitions.hex_96.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasKernelOrderPPowerDegreeCompLeAddStatement
import Definitions.hex_4e.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleGroupIsogenyBasicPropertiesStatement
import Definitions.hex_82.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoIsogenyOmegaAndDualSurjectiveStatement
import Definitions.hex_54.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleGroupExistsFactorThroughIsogenyStatement
import Definitions.hex_32.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuotientKernelSupFrobeniusKernelStatement
import Definitions.hex_da.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupIsogenyHeightEqDualSameDegreeStatement
import Definitions.hex_38.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuotientPDivGroupClosedSubgroupPTorsionStatement
import Definitions.hex_be.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelDegreeLeDieudonneColengthOfHeightOneStatement
import Definitions.hex_6c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenousPDivGroupFinrankOmegaDualStatement
import Definitions.hex_ae.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneFunctorBaseFunctorPropertiesStatement
import Definitions.hex_fc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelDegreeLeDieudonneColength
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_c4.hex_c3.Thm_GlobalTheory_Conormal_map_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Dieu GlobalTheory.Dieu.ColengthDegree
variable {p : ℕ} [Fact p.Prime] (T : Theory p) {k : Type} [Field k] [CharP k p] [PerfectRing k p]

theorem GlobalTheory.Dieu.ColengthDegree.map_comp {X Y Z : PDivGroup p k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    T.map (f ≫ g) = T.map f ∘ₗ T.map g := by sorry
