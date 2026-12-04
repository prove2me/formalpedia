-- Prove2me | Theorems.hex_f3.hex_83.Thm_Formalism_L2_GenusGluing_Gen_intAt_congr
-- name    : Formalism.L2.GenusGluing.Gen.intAt_congr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:13:24.392947+00:00
-- url     : https://prove2.me/theorems/f383167b-9fc4-599e-8a3b-2d51625b46f1
-- title:
--   Gen: int At congr
-- statement:
--   The Gen construction uses the int At congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/GenusApproximationProofs/WeakApproxAllOf.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/GenusApproximationProofs/WeakApproxAllOf.lean#L16-L23

import Definitions.hex_68.hex_ad.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_FactsW
import Definitions.hex_36.hex_e8.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_IdempotentCalculationHolds
import Definitions.hex_b6.hex_3f.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_GlueSmulSame
import Definitions.hex_e5.hex_e6.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_WeakApproxAllOf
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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]

theorem Formalism.L2.GenusGluing.Gen.intAt_congr {n : ℕ} (v : HeightOneSpectrum (𝓞 F))
    {Y Y' : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)} (h : eAt E v • Y = eAt E v • Y') :
    IntAt v Y ↔ IntAt v Y' := by sorry
