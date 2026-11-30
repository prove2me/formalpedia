-- Prove2me | Theorems.hex_f3.hex_8d.Thm_Formalism_GradedWeylDivisibility_ldiag_term0
-- name    : Formalism.GradedWeylDivisibility.ldiag_term0
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:22:10.107227+00:00
-- url     : https://prove2.me/theorems/f38d0c24-8c74-4b88-aab6-66e15328feac
-- title:
--   Graded Weyl Divisibility: ldiag term0
-- statement:
--   The Graded Weyl Divisibility construction uses the ldiag term0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GradedWeylDivisibility/FockSpaceTableaux/FockDiagBound.lean#L67-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GradedWeylDivisibility/FockSpaceTableaux/FockDiagBound.lean#L67-L75

import Definitions.hex_6e.hex_60.Def_Formalism_GradedWeylDivisibility_StatementA
import Definitions.hex_67.hex_f6.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_DomPow
import Definitions.hex_0b.hex_30.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ProdFactorialSupportSubSingle
import Definitions.hex_c0.hex_87.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockDiagBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset
noncomputable section
open Formalism Formalism.GradedWeylDivisibility
open Formalism.REAL (fockF)

theorem Formalism.GradedWeylDivisibility.ldiag_term0 (z : ℂ) (N : ℕ) :
    z * star z * (N : ℂ) = ((Complex.normSq z * N : ℝ) : ℂ) := by sorry
