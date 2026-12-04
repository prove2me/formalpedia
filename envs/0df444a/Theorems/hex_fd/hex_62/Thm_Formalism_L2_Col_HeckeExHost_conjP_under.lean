-- Prove2me | Theorems.hex_fd.hex_62.Thm_Formalism_L2_Col_HeckeExHost_conjP_under
-- name    : Formalism.L2.Col.HeckeExHost.conjP_under
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:53:57.909458+00:00
-- url     : https://prove2.me/theorems/fd6229ed-c1df-581e-ab7e-22e20ddbcd6d
-- title:
--   Hecke Ex Host: conj P under
-- statement:
--   The Hecke Ex Host construction uses the conj P under property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeExHost.lean#L201-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeExHost.lean#L201-L207

import Mathlib
import Definitions.hex_be.hex_c8.Def_Formalism_LocalToGlobal_Columns_HeckeEx
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_a3.hex_81.Def_Formalism_LocalToGlobal_Columns_HeckeExHost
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

theorem Formalism.L2.Col.HeckeExHost.conjP_under (hX : X.Ok) (P : HeightOneSpectrum (𝓞 X.E)) : (conjPrime₂ P).under (𝓞 X.F) = P.under (𝓞 X.F) := by sorry
