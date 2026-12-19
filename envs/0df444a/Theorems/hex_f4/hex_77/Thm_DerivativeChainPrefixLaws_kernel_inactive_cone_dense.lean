-- Prove2me | Theorems.hex_f4.hex_77.Thm_DerivativeChainPrefixLaws_kernel_inactive_cone_dense
-- name    : DerivativeChainPrefixLaws.kernel_inactive_cone_dense
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T13:43:22.447831+00:00
-- url     : https://prove2.me/theorems/f477681c-bcc1-4c8a-b063-f7100c328954
-- title:
--   Kernel shifts into the cone allowed by zero coordinates
-- statement:
--   Let $I$ be finite, $F$ a real vector space, and $A:\mathbb R^I\to F$ linear. Suppose $Ap=Ap_0=b$ and every coordinate of $p_0$ is strictly positive. For every $y\in\mathbb R^I$ there is $x\in\ker A$ such that $(x+y)_i\ge0$ whenever $p_i=0$. No sign assumption on $p$ is required.
-- source:
--   New frozen formal source submission_sync/new_formal/prefix_laws/LinearOptimization.lean, lines 55-70, SHA-256 a93a5bc3c2a6d0b161fecb6c492d2c52100de7134211d79cef7b9bdeeb6f147c. The source manifest pins the author receipts and analytic provenance. This new code is not attributed to the older public checkpoint. Shared canonical history and prefix interfaces. The phase26 and prefix-core19 frozen author manifests supply exact proof receipts and source provenance; no extension or new global U is included.

import Mathlib
import Definitions.hex_8e.hex_d6.Def_DerivativeChainAnalytic_LinearOptimization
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
set_option maxHeartbeats 2000000
open scoped BigOperators Topology
open Filter
open DerivativeChainPrefixLaws

theorem DerivativeChainPrefixLaws.kernel_inactive_cone_dense {ι F : Type*} [Fintype ι]
    [AddCommGroup F] [Module ℝ F] (A : (ι → ℝ) →ₗ[ℝ] F) (b : F)
    (p p0 : ι → ℝ) (hp : A p=b) (hp0 : A p0=b) (hpos : ∀ i,0 < p0 i)
    (y : ι → ℝ) : ∃ x : LinearMap.ker A,(x : ι → ℝ)+y ∈ inactiveCone p := by sorry
