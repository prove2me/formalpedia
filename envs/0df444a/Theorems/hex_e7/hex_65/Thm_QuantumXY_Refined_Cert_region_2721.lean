-- Prove2me | Theorems.hex_e7.hex_65.Thm_QuantumXY_Refined_Cert_region_2721
-- name    : QuantumXY.Refined.Cert.region_2721
-- status  : Proved
-- author  : @alingalatan
-- created : 2026-12-18T20:05:16.039134+00:00
-- url     : https://prove2.me/theorems/e7651740-8542-5c57-917f-6daf3973e0b4
-- title:
--   Quantum XY subdivision certificate for region 2721
-- statement:
--   Write $B$ for the following closed box in the five coordinates $(1+t,y,v,q,r)$, with integer endpoints measured in millionths.
--   $$
--   10^6 B=[1500000,2000000]\times [0,500000]\times [0,500000]\times [312500,375000]\times [281250,1000000].
--   $$
--   The integer subdivision predicate $\operatorname{Cover}(B)$ holds. In other words, the box admits a finite subdivision whose terminal witnesses pass the reference integer tests from §7 of [Galatan, v2](https://doi.org/10.5281/zenodo.25395811). This statement concerns the certificate itself. The real-variable soundness theorem separately interprets each accepted test.
--
--   This region is the output of join 2721 in the published subdivision.
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/FullCover.lean#L8184-L8185

import Definitions.hex_09.hex_ef.Def_QuantumXYIntegerCheck
open QuantumXY.Refined.Cert

theorem QuantumXY.Refined.Cert.region_2721 : Cover ⟨1500000,2000000,0,500000,0,500000,312500,375000,281250,1000000⟩ := by sorry
