-- Prove2me | Theorems.hex_e3.hex_b6.Thm_BramsonQueueing_Classical_PF_node_valid
-- name    : BramsonQueueing.Classical.PF.node_valid
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:09:13.518784+00:00
-- url     : https://prove2.me/theorems/e3b6738f-5d61-5b73-b1da-cf798ac8c0b0
-- title:
--   Kelly and symmetric stations define valid nodes
-- statement:
--   Let $D$ be a station of either eligible type (homogeneous of Kelly type, or symmetric with Erlang-mixture service) satisfying the standing assumptions of Bramson, Sections 2.3–2.4: $\phi(0)=0$, $\phi(n)>0$ for $n>0$, the insertion and service proportions $\beta(\cdot,n)$, $\delta(\cdot,n)$ sum to one over the $n$ occupied positions, positive mean stage lengths for components of positive probability, and finite mean service requirements.
--
--   Then the isolated node built from $D$ — queue states are ordered lists of jobs $(k,s,v)$, an arriving class-$k$ job chooses $s$ stages with probability $p_k(s)$ and is inserted at position $i$ with probability $\beta(i,n+1)$, a job at position $i$ completes a stage at rate $\delta(i,n)\phi(n)/m_k(s)$ and leaves when its last stage is completed — is a valid node: insertion probabilities sum to $1$ for classes of the station and to $0$ otherwise, insertions add one job of the arriving class, removals remove one job of a station class, internal stage changes preserve the class counts and are never self-loops, the total removal and internal rate out of every state is finite, and only station classes are ever present.
--
--   This packages the structural facts (2.21), (2.26), (2.35) of Bramson's Chapter 2 in the form used by the network construction of Section 2.5.
-- source:
--   Bramson, Stability of Queueing Networks (LNM 1950, 2008), Ch. 2, rates (2.21), (2.26) pp. 29-30 and (2.35) p. 36 (PDF pp. 37-38, 44)

import Definitions.hex_cd.hex_d3.Def_BramsonQueueing_Classical_Stations

open scoped NNReal ENNReal
namespace BramsonQueueing.Classical

theorem PF.node_valid {C : Type*} [Fintype C] (D : Station C) (hD : D.Valid) :
    D.node.Valid := by sorry

end BramsonQueueing.Classical
