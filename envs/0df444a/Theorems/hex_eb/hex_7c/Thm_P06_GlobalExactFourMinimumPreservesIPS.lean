-- Prove2me | Theorems.hex_eb.hex_7c.Thm_P06_GlobalExactFourMinimumPreservesIPS
-- name    : P06_GlobalExactFourMinimumPreservesIPS
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T19:51:52.306668+00:00
-- url     : https://prove2.me/theorems/eb7cc63d-9fb4-54f2-8358-794ac90394a1
-- title:
--   Global minimum fresh-covered exact-four completion preserves satisfiability and IPS degree
-- statement:
--   For any finite list of old-variable occurrence deficits, write D for their sum, d for their maximum (zero for the empty list), and M=min(floor(D/2),D−d). Among all finite families of positive clauses with three distinct variables, in which every clause contains a fresh variable, each old variable is used exactly its deficit, precisely F fresh variables are each used four times, and no other fresh variables occur, the displayed fullMinimum is attained and is the exact minimum. It is zero if D=0; one if D=8 and M=4; two if P=floor((2D−8)/3) satisfies 3P+8=2D and P≤M; otherwise it is the least F≥max(3,ceil((2D−3M)/4)) with F≡2D modulo 3, where natural-number subtraction is truncated at zero. Every old Boolean assignment extends by setting all fresh variables to true, so conjunction with an arbitrary original formula preserves satisfiability. Moreover, after adding the actual clause-falsity polynomials and each of the F fresh Boolean polynomials X²−X to any original F₂ polynomial system, semantic IPS certificate existence and, when certificates exist, minimum total degree are unchanged. Optimality is only among positive fresh-covered completions; the theorem asserts no arithmetic-circuit size bound or optimality among unrestricted semantic extensions.
-- source:
--   Combine the public maximum old-stub matching and large-fresh slot optimum with explicit actual-clause constructions, all F=0/1/2 cases, a lower bound for arbitrary fresh-covered competitors, and the public inert IPS degree theorem.

import Definitions.hex_54.hex_24.Def_P06_GlobalExactFourModel

theorem P06_GlobalExactFourMinimumPreservesIPS : SmallFresh.GlobalStatement := by sorry
