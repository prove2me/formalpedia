-- Prove2me | Theorems.hex_f6.hex_d5.Thm_GlobalTheory_TauSmul_main
-- name    : GlobalTheory.TauSmul.main
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:11:22.35782+00:00
-- url     : https://prove2.me/theorems/f6d5d965-b9e3-54f6-9ad8-652813e539f2
-- title:
--   Tau Smul: main
-- statement:
--   The Tau Smul construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTauOfUpperHalfPlaneLatticeSmulSL2Z.lean#L10-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTauOfUpperHalfPlaneLatticeSmulSL2Z.lean#L10-L41

import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_d9.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTauOfUpperHalfPlaneLatticeSmulSL2Z
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Matrix ModularForm ComplexConjugate
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.LatVal ReciprocityTheory.ChartRestriction.L1 Formalism.L2.Th1.F
open GlobalTheory GlobalTheory.TauSmul

theorem GlobalTheory.TauSmul.main : ∀ (γ : SL(2, ℤ)) (τ : ℍ),
    IsTauOf (tauPair (γ • τ)) (UpperHalfPlane.denom γ τ)⁻¹ τ ∧ IsTauOf (tauPair τ) 1 τ := by sorry
