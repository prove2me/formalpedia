-- Prove2me | Theorems.hex_ef.hex_13.Thm_Formalism_MainNotions_Gaps_T0_wt_ext
-- name    : Formalism.MainNotions.Gaps.T0.wt_ext
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T08:41:34.161569+00:00
-- url     : https://prove2.me/theorems/ef133e63-9033-4e68-b36c-8fd9c883b0b7
-- title:
--   T0: wt ext
-- statement:
--   The T0 construction uses the wt ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ThetaLeMsupOfSetC.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ThetaLeMsupOfSetC.lean#L11-L19

import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_dd.hex_aa.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ThetaLeMsupOfSetC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.T0
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}

theorem Formalism.MainNotions.Gaps.T0.wt_ext {w w' : WeightFamilies.Wt D j} (h1 : ∀ τ i, w.aP τ i = w'.aP τ i) (h2 : ∀ τ i, w.aM τ i = w'.aM τ i)
    (h3 : w.n = w'.n) : w = w' := by sorry
