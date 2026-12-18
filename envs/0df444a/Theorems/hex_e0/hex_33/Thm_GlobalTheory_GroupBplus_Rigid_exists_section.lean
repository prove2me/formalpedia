-- Prove2me | Theorems.hex_e0.hex_33.Thm_GlobalTheory_GroupBplus_Rigid_exists_section
-- name    : GlobalTheory.GroupBplus.Rigid.exists_section
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:13:00.635353+00:00
-- url     : https://prove2.me/theorems/e03317fd-b50a-5d96-8703-6283dd0ddd59
-- title:
--   Rigid: exists section
-- statement:
--   The Rigid construction uses the exists section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivisibleExtensionUniqueness.lean#L111-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivisibleExtensionUniqueness.lean#L111-L142

import Mathlib
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_3c.hex_04.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HenselianLocalRingOfIsAdicComplete_9ef685ba288a59a1
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_97.hex_5b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CubeTheorem_0981a103bc2b86e9
import Definitions.hex_e8.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgHomCompEq
import Definitions.hex_c9.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowFlatLocallyQuasiFinite
import Definitions.hex_4b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleExtensionUniqueness
import Theorems.hex_fe.hex_f1.Thm_Formalism_DivisionValues_OperatorNormFrames_exists_section
import Theorems.hex_59.hex_19.Thm_GlobalTheory_CompRat_FixedConst_exists_section
import Theorems.hex_b5.hex_58.Thm_GlobalTheory_ExtendLineBundle_exists_section
import Theorems.hex_7b.hex_4b.Thm_GlobalTheory_GenLimit_exists_section
import Theorems.hex_49.hex_74.Thm_GlobalTheory_GlobalLift_exists_section
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_86.hex_f7.Thm_GlobalTheory_MorAlgIdeal_exists_section
import Theorems.hex_6f.hex_19.Thm_GlobalTheory_MorAlg_exists_section
import Theorems.hex_02.hex_f3.Thm_GlobalTheory_MoveCalc_exists_section
import Theorems.hex_eb.hex_40.Thm_GlobalTheory_SS_LawDef_exists_section
import Theorems.hex_56.hex_50.Thm_GlobalTheory_SS_LiftTorus_exists_section
import Theorems.hex_c8.hex_56.Thm_GlobalTheory_SS_StalkGlue_exists_section
import Theorems.hex_b1.hex_9f.Thm_GlobalTheory_SS_StrictGrp_exists_section
import Theorems.hex_9e.hex_4f.Thm_GlobalTheory_SemiAbelianDescent_exists_section
import Theorems.hex_14.hex_1f.Thm_GlobalTheory_SiegelComparison_exists_section
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_TopOfFamily_exists_section
import Theorems.hex_e6.hex_f5.Thm_GlobalTheory_TorsionSections_exists_section
import Theorems.hex_92.hex_29.Thm_GlobalTheory_UnifUniq_exists_section
import Theorems.hex_6b.hex_b1.Thm_GlobalTheory_UnitTheta_exists_section
import Theorems.hex_b1.hex_b0.Thm_GlobalTheory_WeightPoint_exists_section
import Theorems.hex_7d.hex_7f.Thm_GlobalTheory_ZH_TorsionSection_exists_section
import Theorems.hex_2a.hex_34.Thm_GlobalTheory_ZM_FamOf_exists_section
import Theorems.hex_fd.hex_45.Thm_GlobalTheory_ZM_FamilyScheme_exists_section
import Theorems.hex_43.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionDivision_exists_section

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField MonObj WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Rigid

theorem GlobalTheory.GroupBplus.Rigid.exists_section {S K B C : Type} [CommRing S] [IsDomain S] [IsIntegrallyClosed S] [Field K] [IsAlgClosed K] [Algebra S K]
    [IsFractionRing S K] [CommRing B] [Algebra S B] [Algebra.IsIntegral S B] [CommRing C] [Algebra S C] [Algebra K C]
    [IsScalarTower S K C] (j : B →ₐ[S] C) (hj : Function.Injective j) (m : Ideal B) [m.IsPrime] :
    ∃ σ : B →ₐ[S] S, RingHom.ker σ ≤ m := by sorry
