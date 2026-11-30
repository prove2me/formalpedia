-- Prove2me | Theorems.hex_fd.hex_76.Thm_P2M_GlobalTheory_EtC_ConeChase_comm__8ee383bdfe5c
-- name    : P2M_GlobalTheory_EtC_ConeChase_comm__8ee383bdfe5c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:39:27.811822+00:00
-- url     : https://prove2.me/theorems/fd76060c-5dc6-5451-a2f8-3d81a3553061
-- title:
--   P2 M Global Theory Et C Cone Chase comm  8ee383bdfe5c: P2 M Global Theory Et C Cone Chase comm  8ee383bdfe5c
-- statement:
--   The P2 M Global Theory Et C Cone Chase comm  8ee383bdfe5c construction uses the P2 M Global Theory Et C Cone Chase comm  8ee383bdfe5c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MappingConeResolutionLocalChaseOnSupport.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MappingConeResolutionLocalChaseOnSupport.lean#L49-L51

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_84.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyMappingConeSecondVariableExactStatement
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRulesStatement
import Definitions.hex_66.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafPropertiesStatement
import Definitions.hex_89.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafSectionsExactStatement
import Definitions.hex_ae.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonHypercohomologyOfLocallyExactOnSuppoStatement
import Definitions.hex_11.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MappingConeResolutionLocalChaseOnSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ConeChase
variable {R : Type} [CommRing R]

theorem P2M_GlobalTheory_EtC_ConeChase_comm__8ee383bdfe5c {I J : Cx R} (f : I ⟶ J) (i j : ℤ) {U : Scheme.{0}} (x : Sec (I.X i) U) :
    Sec.map (J.d i j) (Sec.map (f.f i) x) = Sec.map (f.f j) (Sec.map (I.d i j) x) := by sorry

alias «GlobalTheory».«EtC».«ConeChase».«comm'» := P2M_GlobalTheory_EtC_ConeChase_comm__8ee383bdfe5c
