-- Prove2me | Theorems.hex_e0.hex_1e.Thm_Formalism_L2_Col_gz_norm
-- name    : Formalism.L2.Col.gz_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T05:35:38.457228+00:00
-- url     : https://prove2.me/theorems/e01eb862-9ace-5906-b03b-15ccd2fee60c
-- title:
--   Col: gz norm
-- statement:
--   The Col construction uses the gz norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseInst.lean#L293-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseInst.lean#L293-L301

import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_99.hex_af.Def_Formalism_LocalToGlobal_Divisibility_CoeffLemmas
import Definitions.hex_09.hex_80.Def_Formalism_LocalToGlobal_UnitaryNorms_Lemmas
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_40.hex_e0.Def_Formalism_LocalToGlobal_Columns_BaseInst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV
variable (ι : Qb →+* ℂ) (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL] (hE : KQ 1 ≤ LL)

theorem Formalism.L2.Col.gz_norm (a b : ℤ) (p : ℕ) (h : a ^ 2 + b ^ 2 = p) :
    gz ι LL hE a b * (gaussFields ι LL hE).conjO (gz ι LL hE a b) = (p : 𝓞 (gaussFields ι LL hE).E) := by sorry
