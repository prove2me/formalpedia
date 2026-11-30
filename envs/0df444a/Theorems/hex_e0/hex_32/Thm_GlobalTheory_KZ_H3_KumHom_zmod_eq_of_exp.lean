-- Prove2me | Theorems.hex_e0.hex_32.Thm_GlobalTheory_KZ_H3_KumHom_zmod_eq_of_exp
-- name    : GlobalTheory.KZ.H3.KumHom.zmod_eq_of_exp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:23:23.389705+00:00
-- url     : https://prove2.me/theorems/e032b8c2-417d-5402-8a3d-fc04f17fdb0f
-- title:
--   Kum Hom: zmod eq of exp
-- statement:
--   The Kum Hom construction uses the zmod eq of exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerCharacterAdditiveOnCongruence.lean#L46-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerCharacterAdditiveOnCongruence.lean#L46-L62

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_b3.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneHolomorphicGermPropertiesStatement
import Definitions.hex_fa.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlTwoPosRatMobiusBasicLawsStatement
import Definitions.hex_5f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCharacterAdditiveOnCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.H3 GlobalTheory.KZ.H3.KumHom

theorem GlobalTheory.KZ.H3.KumHom.zmod_eq_of_exp {m : ℕ} [NeZero m] (u v w : ZMod m)
    (h : Complex.exp (2 * Real.pi * Complex.I * (u.val : ℂ) / (m : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (v.val : ℂ) / (m : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (w.val : ℂ) / (m : ℂ))) : u = v + w := by sorry
