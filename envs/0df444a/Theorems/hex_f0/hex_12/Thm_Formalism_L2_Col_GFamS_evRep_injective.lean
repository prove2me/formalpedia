-- Prove2me | Theorems.hex_f0.hex_12.Thm_Formalism_L2_Col_GFamS_evRep_injective
-- name    : Formalism.L2.Col.GFamS.evRep_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:01:55.323904+00:00
-- url     : https://prove2.me/theorems/f0129079-7802-5621-9b7e-cd4ab50d6aa6
-- title:
--   GFam S: ev Rep injective
-- statement:
--   The GFam S construction uses the ev Rep injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamSH.lean#L213-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamSH.lean#L213-L214

import Mathlib
import Definitions.hex_ab.hex_35.Def_Formalism_LocalToGlobal_Columns_FiniteDimensionalForms
import Definitions.hex_31.hex_37.Def_Formalism_LocalToGlobal_Columns_GFamS
import Definitions.hex_97.hex_da.Def_Formalism_LocalToGlobal_Columns_GFamSH
import Theorems.hex_21.hex_50.Thm_Formalism_L2_Col_GSD_evRep_injective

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
open Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory
open Formalism.L2.Col.GFamS
variable {K : Type} [Field K] [NumberField K] [StarRing K] (F : GFamS K)
variable {F}
variable (F)
variable {F}
variable (F)

theorem Formalism.L2.Col.GFamS.evRep_injective (h : F.Ok) : Function.Injective (F.evRep h) := by sorry
