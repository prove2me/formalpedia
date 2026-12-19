-- Prove2me | Theorems.hex_e5.hex_9d.Thm_QuantumXY_Refined_Cert_region_2089
-- name    : QuantumXY.Refined.Cert.region_2089
-- status  : Proved
-- author  : @alingalatan
-- created : 2026-12-18T20:04:04.149126+00:00
-- url     : https://prove2.me/theorems/e59d4f2a-b73d-5db6-82bb-681976a7220b
-- title:
--   Quantum XY subdivision certificate for region 2089
-- statement:
--   Write $B$ for the following closed box in the five coordinates $(1+t,y,v,q,r)$, with integer endpoints measured in millionths.
--   $$
--   10^6 B=[1375000,1500000]\times [500000,580403]\times [500000,625000]\times [416687,1000000]\times [375020,437523].
--   $$
--   The integer subdivision predicate $\operatorname{Cover}(B)$ holds. In other words, the box admits a finite subdivision whose terminal witnesses pass the reference integer tests from §7 of [Galatan, v2](https://doi.org/10.5281/zenodo.25395811). This statement concerns the certificate itself. The real-variable soundness theorem separately interprets each accepted test.
--
--   This region is the output of join 2089 in the published subdivision.
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/FullCover.lean#L6288-L6289

import Definitions.hex_09.hex_ef.Def_QuantumXYIntegerCheck
open QuantumXY.Refined.Cert

theorem QuantumXY.Refined.Cert.region_2089 : Cover ⟨1375000,1500000,500000,580403,500000,625000,416687,1000000,375020,437523⟩ := by sorry
