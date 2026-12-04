-- Prove2me | Theorems.hex_f0.hex_61.Thm_Formalism_IndefR_Cx_EigenprojectionMatrices_eigSum_le_comap_of
-- name    : Formalism.IndefR.Cx.EigenprojectionMatrices.eigSum_le_comap_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:09:16.223635+00:00
-- url     : https://prove2.me/theorems/f0612532-25eb-520f-8722-1aa0ef75337d
-- title:
--   Eigenprojection Matrices: eig Sum le comap of
-- statement:
--   The Eigenprojection Matrices construction uses the eig Sum le comap of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxCutEP.lean#L361-L382
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxCutEP.lean#L361-L382

import Mathlib
import Definitions.hex_a0.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutE
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_d8.hex_bd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutEP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2 Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.DIV.CyclotomicLifting
open Formalism.IndefR.Cx.EigenprojectionMatrices

theorem Formalism.IndefR.Cx.EigenprojectionMatrices.eigSum_le_comap_of {k V W I : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f : V →ₗ[k] W) (op : I → Module.End k V) (op' : I → Module.End k W) (hf : ∀ i v, f (op i v) = op' i (f v))
    (C : (I → k) → Prop) : Col.eigSum op C ≤ (Col.eigSum op' C).comap f := by sorry
