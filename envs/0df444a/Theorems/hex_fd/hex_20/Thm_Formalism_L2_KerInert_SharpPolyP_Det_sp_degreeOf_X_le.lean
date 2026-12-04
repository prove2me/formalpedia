-- Prove2me | Theorems.hex_fd.hex_20.Thm_Formalism_L2_KerInert_SharpPolyP_Det_sp_degreeOf_X_le
-- name    : Formalism.L2.KerInert.SharpPolyP.Det.sp_degreeOf_X_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T18:03:22.603243+00:00
-- url     : https://prove2.me/theorems/fd20a0ed-c97a-5329-be8a-2d6f1fc60ccf
-- title:
--   Det: sp degree Of X le
-- statement:
--   The Det construction uses the sp degree Of X le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SharpPoly.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SharpPoly.lean#L51-L54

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

theorem Formalism.L2.KerInert.SharpPolyP.Det.sp_degreeOf_X_le (v u : σ) : degreeOf v (X u : MvPolynomial σ K) ≤ 1 := by sorry
