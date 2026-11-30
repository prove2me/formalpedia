-- Prove2me | Theorems.hex_e9.hex_16.Thm_GlobalTheory_FN_lv_galois_conj
-- name    : GlobalTheory.FN.lv_galois_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:26:45.346749+00:00
-- url     : https://prove2.me/theorems/e916e252-78fe-53f8-8908-cc0d265a0438
-- title:
--   FN: lv galois conj
-- statement:
--   The FN construction uses the lv galois conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LevelNFunctionGaloisConjQExpansion.lean#L18-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LevelNFunctionGaloisConjQExpansion.lean#L18-L76

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_36.hex_9a.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModBasic
import Definitions.hex_20.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelCoeffAndFunctionUnique
import Definitions.hex_ec.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ShimuraReciprocityConjugateFormLevelStatement
import Definitions.hex_91.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularDiscriminantPowMulSlashTwelveMulStatement
import Definitions.hex_da.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagOneUnitConjLiftsSl2IntReductionModStatement
import Definitions.hex_cf.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelNFunctionGaloisConjQExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
open GlobalTheory GlobalTheory.FN

theorem GlobalTheory.FN.lv_galois_conj : ∀ (g : ℂ ≃+* ℂ) (E : Subring ℂ) (N : ℕ) [NeZero N] (d : (ZMod N)ˣ) (w : ℕ) (f : ℍ → ℂ),
    (∀ x ∈ E, g x ∈ E) → ZetaAct g N d → Lv E N w f → ∃ f' : ℍ → ℂ, Lv E N w f' ∧
      ∀ γ γ' : SL(2, ℤ), dg d * redGL N γ' = redGL N γ * dg d →
        QConj g N (fun τ => DD τ ^ w * f (γ • τ)) (fun τ => DD τ ^ w * f' (γ' • τ)) := by sorry
