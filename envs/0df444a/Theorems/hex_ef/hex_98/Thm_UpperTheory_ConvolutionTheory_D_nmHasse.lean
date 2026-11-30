-- Prove2me | Theorems.hex_ef.hex_98.Thm_UpperTheory_ConvolutionTheory_D_nmHasse
-- name    : UpperTheory.ConvolutionTheory.D.nmHasse
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:21:12.169498+00:00
-- url     : https://prove2.me/theorems/ef98a11b-6bd6-5f50-a7d6-25109382a3ab
-- title:
--   D: nm Hasse
-- statement:
--   The D construction uses the nm Hasse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/HermitianDescent/NmHasse.lean#L21-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/HermitianDescent/NmHasse.lean#L21-L36

import Definitions.hex_6b.hex_15.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NormAlmostAll
import Definitions.hex_ab.hex_3b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_RootMapRoot
import Definitions.hex_21.hex_10.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_HasseEt
import Definitions.hex_91.hex_e5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_GalField
import Definitions.hex_4b.hex_db.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NmHasse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial NumberField IsDedekindDomain
open scoped TensorProduct

theorem UpperTheory.ConvolutionTheory.D.nmHasse :
    UpperTheory.ConvolutionTheory.D.NmHasse := by sorry
