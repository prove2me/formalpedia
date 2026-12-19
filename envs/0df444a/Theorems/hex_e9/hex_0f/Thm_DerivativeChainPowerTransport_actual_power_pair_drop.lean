-- Prove2me | Theorems.hex_e9.hex_0f.Thm_DerivativeChainPowerTransport_actual_power_pair_drop
-- name    : DerivativeChainPowerTransport.actual_power_pair_drop
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-19T06:02:18.430164+00:00
-- url     : https://prove2.me/theorems/e90f500b-c569-5151-82a1-a15f52bf28fa
-- title:
--   Pair drop of a polynomial power
-- statement:
--   **Notation.** For polynomials $P,Q$, let $S(P,Q)=\sum_{x}\sum_{y}|x-y|$ over the roots $x$ of $P$ and $y$ of $Q$, with multiplicity. Let $\hat p=p'/\deg p$ be the normalized derivative. Put $A(p)=\dfrac{S(p,p)-S(p,\hat p)}{\deg p}$, $\mathcal E(p)=S(p,\hat p)-\tfrac12S(p,p)-\tfrac12S(\hat p,\hat p)$ and $D(p)=\tfrac12S(p,p)-\tfrac12S(\hat p,\hat p)$.
--
--   **Claim.** For every complex polynomial $p$ of degree $d\ge2$ and every $M\ge1$,
--   $$D(p^M)=M\,d\,A(p)+\mathcal E(p).$$
-- source:
--   Derivative-chain formalization, Lean module PowerDivisorInvariance (October 2026).

import Mathlib
import Definitions.hex_16.hex_fc.Def_DerivativeChainContinuation_PolynomialMoments
import Definitions.hex_57.hex_47.Def_DerivativeChainGini_DivisorAnchorFunctional
import Definitions.hex_a3.hex_e1.Def_DerivativeChainGini_PairDropPolynomialPower
import Definitions.hex_5a.hex_30.Def_DerivativeChainGini_PairDropSignedEnergy
set_option autoImplicit false
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainDivisorAnchor
end DerivativeChainDivisorAnchor
namespace DerivativeChainPowerTransport
end DerivativeChainPowerTransport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial DerivativeChainContinuation DerivativeChainDivisorAnchor
open DerivativeChainPowerTransport

theorem DerivativeChainPowerTransport.actual_power_pair_drop (p : ℂ[X]) (hd : 2 ≤ p.natDegree)
    (M : ℕ) (hM : 1 ≤ M) :
    pairDrop (p^M) (monicDerivative (p^M))=
      (M:ℝ)*p.natDegree*rootAnchor p (monicDerivative p)+divisorEnergy p (monicDerivative p) := by sorry
