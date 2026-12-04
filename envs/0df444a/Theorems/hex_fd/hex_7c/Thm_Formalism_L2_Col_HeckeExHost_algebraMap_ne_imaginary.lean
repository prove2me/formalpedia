-- Prove2me | Theorems.hex_fd.hex_7c.Thm_Formalism_L2_Col_HeckeExHost_algebraMap_ne_imaginary
-- name    : Formalism.L2.Col.HeckeExHost.algebraMap_ne_imaginary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:54:02.6516+00:00
-- url     : https://prove2.me/theorems/fd7c0610-603b-5420-ba79-557269362af7
-- title:
--   Hecke Ex Host: algebra Map ne imaginary
-- statement:
--   The Hecke Ex Host construction uses the algebra Map ne imaginary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeExHost.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeExHost.lean#L30-L38

import Mathlib
import Definitions.hex_be.hex_c8.Def_Formalism_LocalToGlobal_Columns_HeckeEx
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_a3.hex_81.Def_Formalism_LocalToGlobal_Columns_HeckeExHost
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open Formalism.L2.Col.HeckeExHost
open Formalism.L2.Host Formalism.L2.Host.CharEx Formalism.L2.Col.HeckeEx Formalism.L2.DIV
open scoped Pointwise
variable {X : Fields}

theorem Formalism.L2.Col.HeckeExHost.algebraMap_ne_imaginary (hX : X.Ok) {s0 : X.E} (hne : s0 ≠ 0) (hc : star s0 = -s0) (a : X.F) : algebraMap X.F X.E a ≠ s0 := by sorry
