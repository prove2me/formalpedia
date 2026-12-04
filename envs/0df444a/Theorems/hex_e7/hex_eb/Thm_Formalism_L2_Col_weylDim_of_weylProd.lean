-- Prove2me | Theorems.hex_e7.hex_eb.Thm_Formalism_L2_Col_weylDim_of_weylProd
-- name    : Formalism.L2.Col.weylDim_of_weylProd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:15:12.154538+00:00
-- url     : https://prove2.me/theorems/e7eb7932-7d3e-539e-a14a-99801e79d9f0
-- title:
--   Col: weyl Dim of weyl Prod
-- statement:
--   The Col construction uses the weyl Dim of weyl Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InputsWeyl.lean#L16-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InputsWeyl.lean#L16-L40

import Mathlib
import Definitions.hex_a0.hex_80.Def_Formalism_PeriodIntegrals_WeylProd
import Definitions.hex_84.hex_f6.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WeylProd
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_c0.hex_d7.Def_Formalism_LocalToGlobal_Columns_Inputs
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_ac.hex_bd.Def_Formalism_LocalToGlobal_Columns_InputsWeyl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV

theorem Formalism.L2.Col.weylDim_of_weylProd (h : PI.WeylProd) {n : ℕ} (lam : DomWeight n) : WeylDim lam := by sorry
