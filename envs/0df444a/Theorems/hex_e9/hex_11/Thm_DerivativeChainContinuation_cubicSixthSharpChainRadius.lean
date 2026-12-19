-- Prove2me | Theorems.hex_e9.hex_11.Thm_DerivativeChainContinuation_cubicSixthSharpChainRadius
-- name    : DerivativeChainContinuation.cubicSixthSharpChainRadius
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T14:12:53.5361+00:00
-- url     : https://prove2.me/theorems/e91124d7-49f7-478b-87e8-8650d7218174
-- title:
--   Complete sixth-power derivative chain for a monic cubic in a disk
-- statement:
--   Let $q$ be a monic complex polynomial of degree three, let $o\in\mathbb C$ and $R\ge0$, and assume every root $x$ of $q$ satisfies $|x-o|\le R$. There are $z_0,\ldots,z_{17}\in\mathbb C$ and unit complex numbers $a,b$ such that
--
--   - $(q^6)^{(17-i)}(z_i)=0$ for $0\le i\le17$;
--   - $z_0=\frac13\sum_{x\in q.\mathrm{roots}}x$, with roots counted with multiplicity;
--   - $z_{12}=\cdots=z_{17}$ and $q(z_{17})=0$;
--   - $\operatorname{Re}(a\overline b)=0$, and both $i\mapsto\operatorname{Re}(az_i)$ and $i\mapsto\operatorname{Re}(bz_i)$ are nondecreasing;
--   - $\sum_{i=0}^{16}|z_{i+1}-z_i|\le\frac{1+\sqrt{10}}3R$.
--
--   No preexisting chain is assumed. The result includes repeated roots and $R=0$. This is an upper bound for the constructed chain; no optimality of unrestricted chain length is asserted.
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/complete/SixthSharpRadius.lean, lines 6-15, SHA-256 daac670b869c68d409fda68f359a815a8e4ea21aa71b71ed07798475e8636bfb. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Polynomial DerivativeChainPrivate MeasureTheory Set Filter
namespace DerivativeChainContinuation
end DerivativeChainContinuation
open DerivativeChainContinuation
open scoped Topology BigOperators

theorem DerivativeChainContinuation.cubicSixthSharpChainRadius
    (q : Polynomial ℂ) (hq : q.Monic) (hdeg : q.natDegree=3)
    (o : ℂ) (R : ℝ) (hR : 0≤R) (hbound : ∀ x : ℂ,q.eval x=0 → ‖x-o‖≤R) :
    ∃ (z : Fin 18 → ℂ) (a b : ℂ),
      (∀ i,(derivative^[18-(i.val+1)] (q^6)).eval (z i)=0) ∧
      z 0=q.roots.sum/3 ∧ (∀ i : Fin 18, 12 ≤ i.val → z i=z 17) ∧ q.eval (z 17)=0 ∧
      ‖a‖=1 ∧ ‖b‖=1 ∧ (a*starRingEnd ℂ b).re=0 ∧
      Monotone (fun i => (a*z i).re) ∧ Monotone (fun i => (b*z i).re) ∧
      chainCost z≤((1+Real.sqrt 10)/3)*R := by sorry
