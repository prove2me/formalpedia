-- Prove2me | Theorems.hex_e5.hex_93.Thm_GlobalTheory_T_exists_primeIdempotent_CMField
-- name    : GlobalTheory.T.exists_primeIdempotent_CMField
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:31:03.44543+00:00
-- url     : https://prove2.me/theorems/e5937403-1543-5906-9f32-788e27785572
-- title:
--   T: exists prime Idempotent CMField
-- statement:
--   The T construction uses the exists prime Idempotent CMField property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsPrimeIdempotentCMFieldStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsPrimeIdempotentCMFieldStatement.lean#L7-L8

import Mathlib
import Definitions.hex_38.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsPrimeIdempotentCMField
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_b0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsPrimeIdempotentCMFieldStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain NumberField.mixedEmbedding Complex Classical HeckeCharacterZeroLocus.ThmBIn
open scoped TensorProduct ContDiff nonZeroDivisors
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_primeIdempotent_CMField : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ P : HeightOneSpectrum (𝓞 E), ∃ e f, IsPrimeIdem σ P e f := by sorry
