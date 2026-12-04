-- Prove2me | Theorems.hex_e4.hex_76.Thm_Formalism_L2_KerInert_SharpPolyP_Det_sp_degreeOf_sign
-- name    : Formalism.L2.KerInert.SharpPolyP.Det.sp_degreeOf_sign
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T18:18:30.352245+00:00
-- url     : https://prove2.me/theorems/e4762347-6718-54e0-afe6-5eb7a9158044
-- title:
--   Det: sp degree Of sign
-- statement:
--   The Det construction uses the sp degree Of sign property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SharpPoly.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SharpPoly.lean#L19-L21

import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_a6.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SharpPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SharpPolyP Formalism.L2.KerInert.SharpPolyP.Det
variable {K : Type*} [Field K] {σ : Type*}

theorem Formalism.L2.KerInert.SharpPolyP.Det.sp_degreeOf_sign {m : Type*} [Fintype m] [DecidableEq m] (π : Equiv.Perm m) (v : σ) :
    degreeOf v (((Equiv.Perm.sign π : ℤ) : MvPolynomial σ K)) = 0 := by sorry
