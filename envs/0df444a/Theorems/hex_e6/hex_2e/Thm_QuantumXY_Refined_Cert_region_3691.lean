-- Prove2me | Theorems.hex_e6.hex_2e.Thm_QuantumXY_Refined_Cert_region_3691
-- name    : QuantumXY.Refined.Cert.region_3691
-- status  : Proved
-- author  : @alingalatan
-- created : 2026-12-18T20:06:25.222456+00:00
-- url     : https://prove2.me/theorems/e62e1e5e-7908-5842-adbe-85a98ec5799d
-- title:
--   Quantum XY subdivision certificate for region 3691
-- statement:
--   Write $B$ for the following closed box in the five coordinates $(1+t,y,v,q,r)$, with integer endpoints measured in millionths.
--   $$
--   10^6 B=[1500000,1750000]\times [500000,750000]\times [500000,625000]\times [375000,500000]\times [312500,375000].
--   $$
--   The integer subdivision predicate $\operatorname{Cover}(B)$ holds. In other words, the box admits a finite subdivision whose terminal witnesses pass the reference integer tests from §7 of [Galatan, v2](https://doi.org/10.5281/zenodo.25395811). This statement concerns the certificate itself. The real-variable soundness theorem separately interprets each accepted test.
--
--   This region is the output of join 3691 in the published subdivision.
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/FullCover.lean#L11094-L11095

import Definitions.hex_09.hex_ef.Def_QuantumXYIntegerCheck
open QuantumXY.Refined.Cert

theorem QuantumXY.Refined.Cert.region_3691 : Cover ⟨1500000,1750000,500000,750000,500000,625000,375000,500000,312500,375000⟩ := by sorry
