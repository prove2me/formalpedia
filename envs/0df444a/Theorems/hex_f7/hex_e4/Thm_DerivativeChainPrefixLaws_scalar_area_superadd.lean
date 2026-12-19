-- Prove2me | Theorems.hex_f7.hex_e4.Thm_DerivativeChainPrefixLaws_scalar_area_superadd
-- name    : DerivativeChainPrefixLaws.scalar_area_superadd
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T10:53:17.625217+00:00
-- url     : https://prove2.me/theorems/f7e41475-7a42-426c-91d6-c407faea61bb
-- title:
--   Square-root determinant is superadditive for planar positive matrices
-- statement:
--   Let $a,b,c,d,e,f$ be real numbers with $a,c,d,f\ge0$, $ac-b^2\ge0$ and $df-e^2\ge0$. Then
--
--   $$\sqrt{ac-b^2}+\sqrt{df-e^2}\le\sqrt{(a+d)(c+f)-(b+e)^2}.$$
--
--   Equivalently, square-root determinant is superadditive on real symmetric positive semidefinite two-by-two matrices. Singular matrices are included. This is a standard matrix inequality used as supporting covariance mathematics.
-- source:
--   New frozen formal source submission_sync/new_formal/prefix_laws/CovarianceArea.lean, lines 12-30, SHA-256 20b8b0bd85c3e2b9b81544e23a702195642011f48f3a901e89ff388676104a37. The source manifest pins the author receipts and analytic provenance. This new code is not attributed to the older public checkpoint. Shared canonical history and prefix interfaces. The phase26 and prefix-core19 frozen author manifests supply exact proof receipts and source provenance; no extension or new global U is included.

import Mathlib
set_option autoImplicit false
namespace DerivativeChain
end DerivativeChain
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainFiniteHistory
end DerivativeChainFiniteHistory
namespace DerivativeChainPhaseLock
end DerivativeChainPhaseLock
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws
namespace DerivativeChainPrivate
end DerivativeChainPrivate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Matrix
open DerivativeChainPrefixLaws

theorem DerivativeChainPrefixLaws.scalar_area_superadd (a b c d e f : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (hA : 0 ≤ a*c-b^2) (hB : 0 ≤ d*f-e^2) :
    Real.sqrt (a*c-b^2)+Real.sqrt (d*f-e^2) ≤
      Real.sqrt ((a+d)*(c+f)-(b+e)^2) := by sorry
