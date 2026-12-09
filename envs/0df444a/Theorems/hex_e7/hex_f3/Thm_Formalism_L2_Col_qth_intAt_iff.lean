-- Prove2me | Theorems.hex_e7.hex_f3.Thm_Formalism_L2_Col_qth_intAt_iff
-- name    : Formalism.L2.Col.qth_intAt_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T17:44:09.443974+00:00
-- url     : https://prove2.me/theorems/e7f35c99-d522-5d7e-af0b-31f9b5856321
-- title:
--   Col: qth int At iff
-- statement:
--   The Col construction uses the qth int At iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/QthExistsBound.lean#L16-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/QthExistsBound.lean#L16-L28

import Definitions.hex_06.hex_6a.Def_Formalism_LocalToGlobal_Columns_TwQLevU
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalToGlobal_Columns_ChainTwZero
import Definitions.hex_cd.hex_a0.Def_Formalism_LocalToGlobal_Columns_QthExistsBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E))

theorem Formalism.L2.Col.qth_intAt_iff (a : E) : IntAt P a ↔ P.valuation E a ≤ 1 := by sorry
