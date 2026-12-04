-- Prove2me | Theorems.hex_ef.hex_13.Thm_Formalism_L2_GenusGluing_Gen_one_tmul_mem
-- name    : Formalism.L2.GenusGluing.Gen.one_tmul_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:15:15.6018+00:00
-- url     : https://prove2.me/theorems/ef13e962-9de7-5582-8dfd-e17b749bb1a0
-- title:
--   Gen: one tmul mem
-- statement:
--   The Gen construction uses the one tmul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/GenusApproximationProofs/IdempotentCalculationHolds.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/GenusApproximationProofs/IdempotentCalculationHolds.lean#L23-L25

import Definitions.hex_78.hex_20.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GlueExists
import Definitions.hex_36.hex_e8.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_IdempotentCalculationHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GenusGluing Formalism.L2.GenusGluing.Gen
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem Formalism.L2.GenusGluing.Gen.one_tmul_mem (a : Formalism.L2.Herm.Af F) (h : a ∈ Formalism.UG.intAd F) :
    (1 : E) ⊗ₜ[F] a ∈ Formalism.L2.Herm.intAf F E := by sorry
