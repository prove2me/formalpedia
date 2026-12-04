-- Prove2me | Theorems.hex_e8.hex_0f.Thm_GlobalTheory_Reg_extendByZero_const_mul
-- name    : GlobalTheory.Reg.extendByZero_const_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:18:59.598518+00:00
-- url     : https://prove2.me/theorems/e80f4dfb-a9a0-5291-92b5-6eecedb63af7
-- title:
--   Reg: extend By Zero const mul
-- statement:
--   The Reg construction uses the extend By Zero const mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExtendByZeroConstMul.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExtendByZeroConstMul.lean#L9-L11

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

theorem GlobalTheory.Reg.extendByZero_const_mul {p : ℕ} (k : ℕ) (f : Fin p → ℕ) (i : ℕ) :
    Formalism.L2.Pj.ext0 (fun s => k * f s) i = k * Formalism.L2.Pj.ext0 f i := by sorry
