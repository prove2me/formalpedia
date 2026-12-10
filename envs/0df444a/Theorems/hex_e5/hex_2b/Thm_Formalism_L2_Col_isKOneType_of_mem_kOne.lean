-- Prove2me | Theorems.hex_e5.hex_2b.Thm_Formalism_L2_Col_isKOneType_of_mem_kOne
-- name    : Formalism.L2.Col.isKOneType_of_mem_kOne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T08:17:46.022258+00:00
-- url     : https://prove2.me/theorems/e52b376a-887a-5e0c-9b46-e9bca7bf21e3
-- title:
--   Col: is KOne Type of mem k One
-- statement:
--   The Col construction uses the is KOne Type of mem k One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTopLawTw.lean#L395-L414
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTopLawTw.lean#L395-L414

import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
import Definitions.hex_1a.hex_08.Def_Formalism_LocalToGlobal_Columns_ChainTopLawTw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
open Classical
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E))

theorem Formalism.L2.Col.isKOneType_of_mem_kOne {n r c : ℕ} (g : ↥(GLint E n P)) (hg : g ∈ twK1H P n r c) : IsKOneType P (qOf P) c (g : Sp E n ≃ₗ[E] Sp E n) := by sorry
