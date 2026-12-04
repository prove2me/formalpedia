-- Prove2me | Theorems.hex_fa.hex_ef.Thm_GlobalTheory_Reg_wtA_wsmul_eq
-- name    : GlobalTheory.Reg.wtA_wsmul_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:52:49.771769+00:00
-- url     : https://prove2.me/theorems/faef50a9-5ec1-5297-8a91-7a8dc680e001
-- title:
--   Reg: wt A wsmul eq
-- statement:
--   The Reg construction uses the wt A wsmul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExtendByZeroConstMul.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExtendByZeroConstMul.lean#L13-L20

import Mathlib
import Definitions.hex_41.hex_cc.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsAlgebraicOfTrdegEq
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_b8.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsCuspOfIntegralAll
import Definitions.hex_c7.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExtendByZeroConstMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.Reg

theorem GlobalTheory.Reg.wtA_wsmul_eq {D : D7} {j : ℕ} (k : ℕ) (w : WeightFamilies.Wt D j) : wtA (wsmul k w) = k • wtA w := by sorry
