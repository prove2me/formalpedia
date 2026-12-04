-- Prove2me | Theorems.hex_e9.hex_b4.Thm_Formalism_L2_KerInert_SharpPolyP_sp_vanish
-- name    : Formalism.L2.KerInert.SharpPolyP.sp_vanish
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:26:55.660129+00:00
-- url     : https://prove2.me/theorems/e9b45908-a30e-5b2b-86e8-323e1e65a3d5
-- title:
--   Sharp Poly P: sp vanish
-- statement:
--   The Sharp Poly P construction uses the sp vanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SharpPoly.lean#L366-L456
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SharpPoly.lean#L366-L456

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

theorem Formalism.L2.KerInert.SharpPolyP.sp_vanish (w : ι → Fin a → ℕ) (P : Pol ℂ ι a)
    (hw : ∀ x β, IsBor β → eval (pt (fun τ => x τ * β τ)) P = (∏ τ, ∏ r, β τ r r ^ w τ r) * eval (pt x) P)
    (τ0 : ι) (hpos : ∀ r, 1 ≤ w τ0 r) (x : ι → Matrix (Fin a) (Fin a) ℂ) (hx : (x τ0).det = 0) :
    eval (pt x) P = 0 := by sorry
