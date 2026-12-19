-- Prove2me | Theorems.hex_eb.hex_31.Thm_DerivativeChainPhaseLock_rectangle_radical_bound
-- name    : DerivativeChainPhaseLock.rectangle_radical_bound
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T10:53:14.108827+00:00
-- url     : https://prove2.me/theorems/eb31e73f-1252-495e-afd2-2ee907d2759e
-- title:
--   A five-quarters radical bound for normalized rectangles
-- statement:
--   Let $x,y,b,d$ be real, with $x,b,d\ge0$ and
--
--   $$x^2+y^2=1,\qquad b^2=x^2-y^2,\qquad d^2=(x-b)^2+y^2.$$
--
--   Then $b+d\le5/4$. The variable $y$ may have either sign. This scalar estimate bounds the length of the explicit rectangle histories; it does not concern arbitrary source configurations.
-- source:
--   New frozen formal source submission_sync/new_formal/phase_lock/RectangleCertificate.lean, lines 29-47, SHA-256 50f81bd5564a684ccc69de51670ce4776c16d84b5c967527317be4cff5f98d13. The source manifest pins the author receipts and analytic provenance. This new code is not attributed to the older public checkpoint. Shared canonical history and prefix interfaces. The phase26 and prefix-core19 frozen author manifests supply exact proof receipts and source provenance; no extension or new global U is included.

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
set_option maxHeartbeats 2000000
open scoped BigOperators
open DerivativeChainPhaseLock

theorem DerivativeChainPhaseLock.rectangle_radical_bound (x y b d : ℝ)
    (hx : 0 ≤ x) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hxy : x^2+y^2=1) (hbsq : b^2=x^2-y^2)
    (hdsq : d^2=(x-b)^2+y^2) : b+d ≤ 5/4 := by sorry
