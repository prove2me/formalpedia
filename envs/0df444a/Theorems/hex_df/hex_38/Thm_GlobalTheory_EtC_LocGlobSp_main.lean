-- Prove2me | Theorems.hex_df.hex_38.Thm_GlobalTheory_EtC_LocGlobSp_main
-- name    : GlobalTheory.EtC.LocGlobSp.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:47:35.443918+00:00
-- url     : https://prove2.me/theorems/df38f495-0c2c-5261-b2aa-0ab4ab5d9fe8
-- title:
--   Loc Glob Sp: main
-- statement:
--   The Loc Glob Sp construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EquivOfStalkwiseBaseChange.lean#L34-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EquivOfStalkwiseBaseChange.lean#L34-L70

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_be.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceDescentLocalEquivalenceStatement
import Definitions.hex_be.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallEtaleCechNerveResolutionOfSurjectiveStatement
import Definitions.hex_ef.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyEquivalenceOfStrictlyHenselianStaStatement
import Definitions.hex_69.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoveringsRefineOfCechConerveProperty
import Definitions.hex_0a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyEquivalenceBasicProperties
import Definitions.hex_23.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivOfStalkwiseBaseChange
import Theorems.hex_2a.hex_51.Thm_GlobalTheory_EtC_BcCoprod_main
import Theorems.hex_ef.hex_d1.Thm_GlobalTheory_EtC_Descent_main
import Theorems.hex_da.hex_a6.Thm_GlobalTheory_EtC_FreeCofan_main
import Theorems.hex_4d.hex_df.Thm_GlobalTheory_EtC_FreeHom_main
import Theorems.hex_ab.hex_0c.Thm_GlobalTheory_EtC_HCElements_main
import Theorems.hex_28.hex_48.Thm_GlobalTheory_EtC_HCEqv_main
import Theorems.hex_00.hex_ab.Thm_GlobalTheory_EtC_HCZero_main
import Theorems.hex_c0.hex_b9.Thm_GlobalTheory_EtC_HCofan_main
import Theorems.hex_13.hex_7b.Thm_GlobalTheory_EtC_RingContH_main
import Theorems.hex_31.hex_9e.Thm_GlobalTheory_EtC_RingCont_main
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.LocGlobSp

theorem GlobalTheory.EtC.LocGlobSp.main : ∀ (R : Type) [CommRing R] (F : Shv R) (S : Scheme.{0}) (E E' : Spc) (α : E ⟶ E') (p : E' ⟶ sch.obj S), Finitary F → QcqsOver (α ≫ p) → QcqsOver p → (∀ (O : Type) [CommRing O] (s : Spec (CommRingCat.of O) ⟶ S), IsStalk O s → Eqv R ((bcMap α p).app (Over.mk s)) F) → Eqv R α F := by sorry
