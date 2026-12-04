-- Prove2me | Theorems.hex_f5.hex_3b.Thm_Formalism_L2_Col_GSD_iSup_extL
-- name    : Formalism.L2.Col.GSD.iSup_extL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:16:11.711885+00:00
-- url     : https://prove2.me/theorems/f53b4be5-8d92-51bd-9f8e-b010312837dc
-- title:
--   GSD: i Sup ext L
-- statement:
--   The GSD construction uses the i Sup ext L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrzoPairAtZeroRight.lean#L170-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrzoPairAtZeroRight.lean#L170-L184

import Mathlib
import Definitions.hex_b1.hex_4b.Def_Formalism_LocalToGlobal_Columns_BrzColLatOneLattice
import Definitions.hex_d2.hex_3a.Def_Formalism_LocalToGlobal_Columns_BrzoPairAtZeroRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLattices.TraceIntegrality Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K) (h : S.Ok) (hf : S.Free)

theorem Formalism.L2.Col.GSD.iSup_extL : (⨆ c, S.extL h hf c) = S.intDel := by sorry
