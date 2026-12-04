-- Prove2me | Theorems.hex_ee.hex_ab.Thm_Formalism_L2_KerInert_SharpPolyP_sp_eval_frDet
-- name    : Formalism.L2.KerInert.SharpPolyP.sp_eval_frDet
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T15:23:43.080598+00:00
-- url     : https://prove2.me/theorems/eeab6f92-63a5-55df-bc37-e4ec82a4b4a5
-- title:
--   Sharp Poly P: sp eval fr Det
-- statement:
--   The Sharp Poly P construction uses the sp eval fr Det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SharpPoly.lean#L302-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SharpPoly.lean#L302-L306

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
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SharpPolyP
open Formalism.L2.Ker Formalism.L2.DIV Formalism.BasicNotions Formalism.L2.KerInert.SharpPolyP.Det
variable {ι : Type} [Fintype ι] {a : ℕ}

theorem Formalism.L2.KerInert.SharpPolyP.sp_eval_frDet (x : ι → Matrix (Fin a) (Fin a) ℂ) (τ : ι) : eval (pt x) (frDet ℂ a τ) = (x τ).det := by sorry
