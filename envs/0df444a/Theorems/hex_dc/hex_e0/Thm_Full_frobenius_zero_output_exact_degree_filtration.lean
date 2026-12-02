-- Prove2me | Theorems.hex_dc.hex_e0.Thm_Full_frobenius_zero_output_exact_degree_filtration
-- name    : Full.frobenius_zero_output_exact_degree_filtration
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T12:15:30.185449+00:00
-- url     : https://prove2.me/theorems/dce06995-7d5e-545f-b55c-ce49342e2be4
-- title:
--   Exact degree filtration for ordered Frobenius gate vectors
-- statement:
--   Over F₂[x₁,…,xₙ], an ordered binary division-free arithmetic DAG computes (h,U) by mapping constants to (c,0), variables xᵢ to (xᵢ,eᵢ), addition to componentwise addition, and multiplication of (a,A),(b,B) to (ab,b²A+aB). Syntactic degree is zero for constants, one for variables, maximum for addition, and sum for multiplication, including gates whose output cancels. For μ(β)=Σᵢ⌈βᵢ/2⌉, Boolean polynomials Bᵢ=xᵢ²+xᵢ, and Eᵢⱼ=Bⱼeᵢ+Bᵢeⱼ (i<j), the zero-output vectors at degree at most d are exactly the F₂-span of x^βEᵢⱼ with μ(β)≤d−2, equivalently exactly those U with each coordinate supported at μ≤d−1 and ΣᵢBᵢUᵢ=0. Further, (f,U) is realizable at degree at most d iff totalDegree(f)≤d, each Uᵢ is supported at μ≤d−1, and ΣᵢBᵢUᵢ=f²+f. Circuit size is unrestricted; unfolding preserves ordinary syntactic degree but no polynomial size bound is asserted.
-- source:
--   NOTE:148; source commit 949a78f3c5e5ec4d03bcf85d3cab06f24e9f1b3c

import Definitions.hex_0e.hex_0e.Def_FrobeniusZeroOutputExactDegreeFiltration

theorem Full.frobenius_zero_output_exact_degree_filtration : FrobeniusZeroOutputExactDegreeFiltration.FullStatement := by sorry
