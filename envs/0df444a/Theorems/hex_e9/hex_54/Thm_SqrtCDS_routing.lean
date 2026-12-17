-- Prove2me | Theorems.hex_e9.hex_54.Thm_SqrtCDS_routing
-- name    : SqrtCDS.routing
-- status  : Proved
-- author  : @Kevin Bogner
-- created : 2026-12-17T06:20:19.74246+00:00
-- url     : https://prove2.me/theorems/e9548d95-81dd-5c2a-a59b-51a23849dc82
-- title:
--   One-round routing for binary inner product requires $\Omega(\sqrt n)$ entanglement of formation
-- statement:
--   Alice receives an unknown qubit $Q$ and an $n$-bit string $x$. Bob receives an $n$-bit string $y$. They share an arbitrary finite-dimensional state $\omega_{LR}$ independent of the inputs. They apply isometries
--
--   $$
--   A_x\colon Q\otimes L\to X\otimes U,\qquad
--   B_y\colon R\to Y\otimes V
--   $$
--
--   and simultaneously exchange $U$ from Alice to Bob and $Y$ from Bob to Alice. If the binary inner product is zero, Alice recovers the qubit from $XY$. If it is one, Bob recovers it from $UV$. Each decoder may use both strings.
--
--   For each pair let $\varepsilon_{xy}$ bound the unhalved diamond norm of the difference between the selected receiver's channel and the identity. This uses the full trace norm on arbitrary mixed inputs with any finite reference. Suppose the mean over independent uniform strings satisfies
--
--   $$
--   \mathbb E_{x,y}\varepsilon_{xy}\le 1/10.
--   $$
--
--   There are universal $c>0$ and $n_0$ such that for all $n\ge n_0$,
--
--   $$
--   E_F(\omega_{LR})\ge c\sqrt n.
--   $$
--
--   Entanglement of formation is the infimum of average marginal entropy in bits over finite pure-state decompositions. Communication and local memory are unrestricted.
-- source:
--   https://github.com/kevinbogner/sqrt-CDS/blob/37edfaced1acb1d52d74996767aa7fc4be917118/Proofs.lean#L108-L114

import Definitions.hex_a3.hex_62.Def_SqrtCDS_Model

open QuantumCDS

theorem SqrtCDS.routing : RoutingLowerBound := by sorry
