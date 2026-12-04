-- Prove2me | Theorems.hex_f1.hex_b2.Thm_P2M_UpperTheory_V_Lit_Dr_geo___496d876a92f9
-- name    : P2M_UpperTheory_V_Lit_Dr_geo___496d876a92f9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:49:42.538585+00:00
-- url     : https://prove2.me/theorems/f1b2a548-efba-5fe4-b07e-53e84f7de215
-- title:
--   P2 M Upper Theory V Lit Dr geo   496d876a92f9: P2 M Upper Theory V Lit Dr geo   496d876a92f9
-- statement:
--   The P2 M Upper Theory V Lit Dr geo   496d876a92f9 construction uses the P2 M Upper Theory V Lit Dr geo   496d876a92f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/DifferentialTranslates/SandMemCone.lean#L101-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/DifferentialTranslates/SandMemCone.lean#L101-L102

import Definitions.hex_68.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DeRham
import Definitions.hex_e5.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_DifferentiableAtOm
import Definitions.hex_43.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_SandMemCone
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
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

theorem P2M_UpperTheory_V_Lit_Dr_geo___496d876a92f9 (γ : (⊤ : Subgroup (GL (Fin a) E))) :
    (geo ho U Ξ).ξ γ = Ξ.mat (GeneralLinearGroup.map (pInf E) (ratGL E a γ.1)) := by sorry

alias «UpperTheory».«V».«Lit».«Dr».«geo_ξ» := P2M_UpperTheory_V_Lit_Dr_geo___496d876a92f9
