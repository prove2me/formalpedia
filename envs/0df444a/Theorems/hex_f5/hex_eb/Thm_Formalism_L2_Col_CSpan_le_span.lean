-- Prove2me | Theorems.hex_f5.hex_eb.Thm_Formalism_L2_Col_CSpan_le_span
-- name    : Formalism.L2.Col.CSpan_le_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T08:15:05.442806+00:00
-- url     : https://prove2.me/theorems/f5eb4278-b513-4101-84e7-05b84af1b2ba
-- title:
--   Col: CSpan le span
-- statement:
--   The Col construction uses the CSpan le span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFnLemmas.lean#L480-L510
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFnLemmas.lean#L480-L510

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
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.CSpan_le_span (s : K →+* ℂ) (lam : ι → DomWeight n) :
    CSpan lam ≤ Submodule.span ℂ ((fun P => MvPolynomial.map s P) '' (VV K lam : Set (MvPolynomial (ι × Fin n × Fin n) K))) := by sorry
