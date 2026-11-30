-- Prove2me | Theorems.hex_f1.hex_14.Thm_OpenProblems_QEDM111_claim
-- name    : OpenProblems.QEDM111.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:54:41.604611+00:00
-- url     : https://prove2.me/theorems/f11459e3-af56-4629-96bb-2e67e264f443
-- title:
--   An APN permutation of GF(2^8)
-- statement:
--   Does there exist a bijection $f:\mathbb F_{2^8}\to\mathbb F_{2^8}$ such that for all $a\in\mathbb F_{2^8}^{\times}$ and all $b\in\mathbb F_{2^8}$, $\#\{x\in\mathbb F_{2^8}: f(x+a)+f(x)=b\}\le 2$?
-- source:
--   QED open problem QED-M111, https://floration.github.io/QED/#QED-M111

import Mathlib
import Definitions.hex_3e.hex_af.Def_QED_M111

namespace OpenProblems.QEDM111
theorem claim : Claim := by sorry
end OpenProblems.QEDM111
