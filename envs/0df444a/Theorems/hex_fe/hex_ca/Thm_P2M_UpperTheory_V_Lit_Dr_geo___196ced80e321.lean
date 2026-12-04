-- Prove2me | Theorems.hex_fe.hex_ca.Thm_P2M_UpperTheory_V_Lit_Dr_geo___196ced80e321
-- name    : P2M_UpperTheory_V_Lit_Dr_geo___196ced80e321
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:49:27.882717+00:00
-- url     : https://prove2.me/theorems/feca58fa-4e71-55cd-8502-2b9d352c0fcb
-- title:
--   P2 M Upper Theory V Lit Dr geo   196ced80e321: P2 M Upper Theory V Lit Dr geo   196ced80e321
-- statement:
--   The P2 M Upper Theory V Lit Dr geo   196ced80e321 construction uses the P2 M Upper Theory V Lit Dr geo   196ced80e321 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/DifferentialTranslates/SandMemCone.lean#L98-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/DifferentialTranslates/SandMemCone.lean#L98-L99

import Definitions.hex_68.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DeRham
import Definitions.hex_e5.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_DifferentiableAtOm
import Definitions.hex_43.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_SandMemCone
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Lit UpperTheory.V.Lit.Dr
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [IsTotallyComplex E]
variable (ho : IsOpen (cone E a)) (U : Subgroup (GL (Fin a) (Af E))) (Ξ : AlgRep E a)

theorem P2M_UpperTheory_V_Lit_Dr_geo___196ced80e321 (γ : (⊤ : Subgroup (GL (Fin a) E))) (s : GL (Fin a) (Af E) ⧸ U) :
    (geo ho U Ξ).σ γ s = GeneralLinearGroup.map (algebraMap E (Af E)) γ.1 • s := by sorry

alias «UpperTheory».«V».«Lit».«Dr».«geo_σ» := P2M_UpperTheory_V_Lit_Dr_geo___196ced80e321
