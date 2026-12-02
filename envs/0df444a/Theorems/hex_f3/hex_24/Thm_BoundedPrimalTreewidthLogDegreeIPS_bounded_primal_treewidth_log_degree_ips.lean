-- Prove2me | Theorems.hex_f3.hex_24.Thm_BoundedPrimalTreewidthLogDegreeIPS_bounded_primal_treewidth_log_degree_ips
-- name    : BoundedPrimalTreewidthLogDegreeIPS.bounded_primal_treewidth_log_degree_ips
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T14:12:37.993179+00:00
-- url     : https://prove2.me/theorems/f3242d8c-724c-58e1-8c73-1d00e142b05c
-- title:
--   Log-degree IPS certificates for bounded-primal-treewidth CNFs
-- statement:
--   Open candidate. Over F₂, let φ be an explicitly listed CNF on n ≥ 2 variables, and suppose φ is unsatisfiable on Boolean assignments. If its primal graph has treewidth at most w, represented by a genuine finite rooted bag-tree decomposition (all vertices and primal edges covered, bags containing each vertex connected, every bag of size at most w+1, and each clause's variables together in a bag), then there is one topologically ordered shared division-free arithmetic DAG C over the original variables, one distinct placeholder y_j for each clause falsification polynomial, and one distinct placeholder z_i for each Boolean axiom x_i²+x_i. A single selected output C(x,y,z) satisfies both exact formal identities C(x,0,0)=0 and C(x,clauseFalsities,BooleanAxioms)=1, and is linear in all y_j and z_i with coefficients in F₂[x]. For one absolute constant K independent of n, w, and φ, the joint semantic total degree is at most K(w+1)(1+⌊log₂(n+1)⌋), and the number of explicit shared-DAG nodes is at most 2^(K(w+1)(1+⌊log₂(n+1)⌋)). This is an existence assertion only; it does not claim a construction algorithm or a proof.
-- source:
--   P06:368; fixed GitLab source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4: https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4/research-archive/math-seats/live/2026-11-29/P06v220261129T231945Z01-P06v220261129T231945Z01.jsonl#L1

import Definitions.hex_98.hex_6f.Def_Def_BoundedPrimalTreewidthLogDegreeIPS

theorem BoundedPrimalTreewidthLogDegreeIPS.bounded_primal_treewidth_log_degree_ips : BoundedPrimalTreewidthLogDegreeIPS.FullClaim := by sorry
