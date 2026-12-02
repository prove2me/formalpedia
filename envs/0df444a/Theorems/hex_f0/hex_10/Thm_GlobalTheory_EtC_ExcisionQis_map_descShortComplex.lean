-- Prove2me | Theorems.hex_f0.hex_10.Thm_GlobalTheory_EtC_ExcisionQis_map_descShortComplex
-- name    : GlobalTheory.EtC.ExcisionQis.map_descShortComplex
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T16:03:55.69866+00:00
-- url     : https://prove2.me/theorems/f01006c6-c1cb-5ab2-8266-9af1d412318b
-- title:
--   Excision Qis: map desc Short Complex
-- statement:
--   The Excision Qis construction uses the map desc Short Complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExcisionConeMapQuasiIso.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExcisionConeMapQuasiIso.lean#L14-L22

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_c1.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayMapCompAlgebraMap
import Definitions.hex_b6.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactMappingConeResolutionHomotopyEquiv
import Definitions.hex_a4.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNaturalHomotopyEquivChainsConstantPresheaf
import Definitions.hex_92.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeEtaleSheafExcisionShortExactStatement
import Definitions.hex_47.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExcisionConeMapQuasiIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ExcisionQis

theorem GlobalTheory.EtC.ExcisionQis.map_descShortComplex {C : Type*} [Category C] [Abelian C] {K₁ K₂ L₁ L₂ M : CochainComplex C ℤ}
    (f' : K₁ ⟶ K₂) (g' : K₂ ⟶ M) (w' : f' ≫ g' = 0) (f : L₁ ⟶ L₂) (g : L₂ ⟶ M) (w : f ≫ g = 0)
    (a : K₁ ⟶ L₁) (b : K₂ ⟶ L₂) (comm : f' ≫ b = a ≫ f) (hg : g' = b ≫ g) :
    mappingCone.map f' f a b comm ≫ mappingCone.descShortComplex (ShortComplex.mk f g w) =
      mappingCone.descShortComplex (ShortComplex.mk f' g' w') := by sorry
