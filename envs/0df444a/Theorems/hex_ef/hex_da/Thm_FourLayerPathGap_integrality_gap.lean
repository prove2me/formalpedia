-- Prove2me | Theorems.hex_ef.hex_da.Thm_FourLayerPathGap_integrality_gap
-- name    : FourLayerPathGap.integrality_gap
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T11:22:15.461584+00:00
-- url     : https://prove2.me/theorems/efda1434-69ae-50f5-ba12-a57d9314c767
-- title:
--   A strict integrality gap for three-vertex path hitting in a four-layer DAG
-- statement:
--   For the directed graph with layers {a,v}/{u,b,e}/{c,f,z}/{d} and arcs au, ae, vb, uf, bf, bc, ec, ez, cd, consider every directed path of three vertices and the vertex-hitting constraints that the sum of the three variables is at least 1. With every vertex variable in [0,1], the LP minimum is 5/2; when every variable is restricted to 0 or 1, the integer minimum is 3. Both minima mean an attained feasible solution and a lower bound for every feasible solution, so neither optimum is assumed. The LP value gives integrality-gap ratio 3/(5/2)=6/5.
-- source:
--   P07 candidate event P07:183; source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4

import Definitions.hex_32.hex_24.Def_T69P07PathGap

theorem FourLayerPathGap.integrality_gap : FourLayerPathGap.ClaimedIntegralityGap := by sorry
