-- Prove2me | Theorems.hex_f7.hex_17.Thm_Formalism_IndefR_Cx_EigenprojectionMatrices_linF_commute
-- name    : Formalism.IndefR.Cx.EigenprojectionMatrices.linF_commute
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:09:21.909164+00:00
-- url     : https://prove2.me/theorems/f71709e8-6c29-50da-a87d-4f0bd2e3abc0
-- title:
--   Eigenprojection Matrices: lin F commute
-- statement:
--   The Eigenprojection Matrices construction uses the lin F commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxCutEP.lean#L131-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxCutEP.lean#L131-L135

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
variable {n d : ℕ} {I : Type}

theorem Formalism.IndefR.Cx.EigenprojectionMatrices.linF_commute {M M' : Matrix (Fin n) (Fin n) ℂ} (h : M * M' = M' * M) :
    Commute (Matrix.toLin' M) (Matrix.toLin' M') := by sorry
