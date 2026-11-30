-- Prove2me | Theorems.hex_ea.hex_b6.Thm_Formalism_L2_Col_evV_rhoVr_tr
-- name    : Formalism.L2.Col.evV_rhoVr_tr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T05:57:09.560048+00:00
-- url     : https://prove2.me/theorems/eab675a7-6bac-4c27-808c-311b82227c54
-- title:
--   Col: ev V rho Vr tr
-- statement:
--   The Col construction uses the ev V rho Vr tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFnLemmas.lean#L263-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFnLemmas.lean#L263-L277

import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Forms Matrix MvPolynomial Formalism.L2.DIV
open Formalism.REAL (fockF)
open Formalism.GradedWeylDivisibility (blockAct)
open scoped ComplexOrder Pointwise
variable {E K : Type} [Field E] [Field K] {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.evV_rhoVr_tr (emb : ι → E →+* K) (J : Matrix (Fin n) (Fin n) E) (lam : ι → DomWeight n) (s : K →+* ℂ)
    (γ : GL (Fin n) E) (F : VV K lam) (y y' : Frames (gramC J (embAt s emb)))
    (h : IsTr (atInf (embAt s emb) (γ : Matrix (Fin n) (Fin n) E)) y' y) :
    evV emb J lam s (rhoVr emb lam γ F) y = evV emb J lam s F y' := by sorry
