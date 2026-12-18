-- Prove2me | Theorems.hex_f2.hex_96.Thm_MultiQHT_lemma_4_6
-- name    : MultiQHT.lemma_4_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:05:13.790994+00:00
-- url     : https://prove2.me/theorems/f296ebeb-7b8d-5983-b561-b6ca6b12f7e4
-- title:
--   Lemma 4.6 — pseudo-Hermitian identity $\operatorname{Tr}[A\wedge B]=\lim_{\epsilon\searrow0}\operatorname{Tr}[A(A\vee B+\epsilon\mathbf1)^{-1}B]$
-- statement:
--   Let $A,B\ge0$ be positive semidefinite trace-class operators on a separable Hilbert space. Then $\operatorname{Tr}[A\wedge B]=\operatorname{Tr}[A(A\vee B)^{-1}B]$, the right side being $\lim_{\epsilon\searrow0}\operatorname{Tr}[A(A\vee B+\epsilon\mathbf1)^{-1}B]$. That is, the limit exists and equals $\operatorname{Tr}[A\wedge B]$.
--
--   Differences from the source:
--   - encoding: trace-class operators and Tr on a separable Hilbert space; Tr of a real quantity → published IsModulusTraceClass and basisOperatorTrace (scalar field ℂ); real quantities as the real part of the trace; reason: the basis trace is the trace on trace-class operators and is basis independent; every trace compared is real; same instances
--   - encoding: A ∧ B = (A + B − |A − B|)/2 (18) → opMin A B = (1/2)(A + B − CFC.abs (A − B)); reason: CFC.abs X is the positive square root of X†X, the operator modulus; same operator
--   - encoding: lim_{ε↘0} Tr[A(A ∨ B + ε1)⁻¹B] → Tendsto of ε ↦ Tr[A · Ring.inverse(A ∨ B + ε1) · B] (complex trace) along 𝓝[>] 0 to Tr[A ∧ B]; reason: for ε > 0 the operator A ∨ B + ε1 is invertible and Ring.inverse is its bounded inverse; the statement asserts both existence and value of the limit
-- source:
--   arXiv:2606.06246v1, Lemma 4.6, p. 12

import Mathlib
import Definitions.hex_2a.hex_00.Def_QAlgorithms_Papers_Independent_Next46_P02
import Definitions.hex_cf.hex_ef.Def_MultiQHT_Operators

open QAlgorithms.Papers.Independent.Next46.P02 Filter
open scoped Topology

/-!
Lemma 4.6 of H.-C. Cheng and P.-C. Liu, arXiv:2606.06246v1, p. 12 (pseudo-Hermitian identity):
`Tr[A ∧ B] = Tr[A (A ∨ B)⁻¹ B]`, the right side understood as `lim_{ε↘0} Tr[A (A ∨ B + ε1)⁻¹ B]`.
The inverse of `A ∨ B + ε1` (`ε > 0`) is the bounded inverse (`Ring.inverse`).
-/

namespace MultiQHT

/-- Lemma 4.6 (85): for positive semidefinite trace-class `A, B`, the limit
`lim_{ε↘0} Tr[A (A ∨ B + ε1)⁻¹ B]` exists and equals `Tr[A ∧ B]` (as complex numbers). -/
theorem lemma_4_6 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (A B : H →L[ℂ] H) (hA : 0 ≤ A) (hAtr : IsModulusTraceClass A)
    (hB : 0 ≤ B) (hBtr : IsModulusTraceClass B) :
    Tendsto (fun ε : ℝ => basisOperatorTrace (A * Ring.inverse (opMax A B + (ε : ℂ) • 1) * B))
      (𝓝[>] 0) (𝓝 (basisOperatorTrace (opMin A B))) := by sorry

end MultiQHT
