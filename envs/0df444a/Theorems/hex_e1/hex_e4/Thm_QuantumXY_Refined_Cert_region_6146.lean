-- Prove2me | Theorems.hex_e1.hex_e4.Thm_QuantumXY_Refined_Cert_region_6146
-- name    : QuantumXY.Refined.Cert.region_6146
-- status  : Proved
-- author  : @alingalatan
-- created : 2026-12-18T20:08:49.145959+00:00
-- url     : https://prove2.me/theorems/e1e41bf4-57fc-5e57-a812-05051a8f7ee0
-- title:
--   Quantum XY subdivision certificate for region 6146
-- statement:
--   Write $B$ for the following closed box in the five coordinates $(1+t,y,v,q,r)$, with integer endpoints measured in millionths.
--   $$
--   10^6 B=[1562500,1625000]\times [375000,500000]\times [500000,625000]\times [500000,1000000]\times [460242,1000000].
--   $$
--   The integer subdivision predicate $\operatorname{Cover}(B)$ holds. In other words, the box admits a finite subdivision whose terminal witnesses pass the reference integer tests from §7 of [Galatan, v2](https://doi.org/10.5281/zenodo.25395811). This statement concerns the certificate itself. The real-variable soundness theorem separately interprets each accepted test.
--
--   This region is the output of join 6146 in the published subdivision.
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/FullCover.lean#L18459-L18460

import Definitions.hex_09.hex_ef.Def_QuantumXYIntegerCheck
open QuantumXY.Refined.Cert

theorem QuantumXY.Refined.Cert.region_6146 : Cover ⟨1562500,1625000,375000,500000,500000,625000,500000,1000000,460242,1000000⟩ := by sorry
