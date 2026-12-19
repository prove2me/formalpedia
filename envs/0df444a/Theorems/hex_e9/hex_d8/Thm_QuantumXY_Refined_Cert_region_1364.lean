-- Prove2me | Theorems.hex_e9.hex_d8.Thm_QuantumXY_Refined_Cert_region_1364
-- name    : QuantumXY.Refined.Cert.region_1364
-- status  : Proved
-- author  : @alingalatan
-- created : 2026-12-18T20:04:56.459721+00:00
-- url     : https://prove2.me/theorems/e9d8799d-6ef9-5303-af40-7d7c1d40fab3
-- title:
--   Quantum XY subdivision certificate for region 1364
-- statement:
--   Write $B$ for the following closed box in the five coordinates $(1+t,y,v,q,r)$, with integer endpoints measured in millionths.
--   $$
--   10^6 B=[1250000,1500000]\times [500000,660807]\times [0,1000000]\times [333347,416687]\times [250013,1000000].
--   $$
--   The integer subdivision predicate $\operatorname{Cover}(B)$ holds. In other words, the box admits a finite subdivision whose terminal witnesses pass the reference integer tests from §7 of [Galatan, v2](https://doi.org/10.5281/zenodo.25395811). This statement concerns the certificate itself. The real-variable soundness theorem separately interprets each accepted test.
--
--   This region is the output of join 1364 in the published subdivision.
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/FullCover.lean#L4113-L4114

import Definitions.hex_09.hex_ef.Def_QuantumXYIntegerCheck
open QuantumXY.Refined.Cert

theorem QuantumXY.Refined.Cert.region_1364 : Cover ⟨1250000,1500000,500000,660807,0,1000000,333347,416687,250013,1000000⟩ := by sorry
