-- Prove2me | Theorems.hex_f0.hex_90.Thm_Formalism_MainNotions_product_zeroth_first_parts_uniform_bound_mono
-- name    : Formalism.MainNotions.product_zeroth_first_parts.uniform_bound_mono
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:17:21.972735+00:00
-- url     : https://prove2.me/theorems/f0905b2f-be4b-51c4-9a45-0ec14211b171
-- title:
--   product zeroth first parts: uniform bound mono
-- statement:
--   The product zeroth first parts construction uses the uniform bound mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LogbAddOneNonneg.lean#L19-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LogbAddOneNonneg.lean#L19-L45

import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_4c.hex_91.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LogbAddOneNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_zeroth_first_parts

theorem Formalism.MainNotions.product_zeroth_first_parts.uniform_bound_mono {C C' : ℝ} (hC : C ≤ C') (h : ExportAllConjugates C) : ExportAllConjugates C' := by sorry
