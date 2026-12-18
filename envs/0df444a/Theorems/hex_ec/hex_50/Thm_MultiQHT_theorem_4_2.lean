-- Prove2me | Theorems.hex_ec.hex_50.Thm_MultiQHT_theorem_4_2
-- name    : MultiQHT.theorem_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:05:10.641035+00:00
-- url     : https://prove2.me/theorems/ec5066f9-6bb2-5124-b159-76fa2204bc4e
-- title:
--   Theorem 4.2 — harmonic-mean bound $s\wedge(1-s)\,\mathrm{HM}_s(A,B)\le\operatorname{Tr}[A\wedge B]\le\mathrm{HM}_s(A,B)$ and its upper comparisons
-- statement:
--   For trace-class $A,B\ge0$ on a separable, possibly infinite-dimensional Hilbert space, with Nussbaum–Szkoła distributions $(P,Q)$, and for every $s\in(0,1)$:
--   $$s\wedge(1-s)\operatorname{Tr}[P\wedge Q]\le s\wedge(1-s)\operatorname{Tr}[P\,!_s\,Q]\le\operatorname{Tr}[A\wedge B]\le\operatorname{Tr}[P\,!_s\,Q],$$
--   and moreover $\operatorname{Tr}[P\,!_s\,Q]\le\frac{1}{s\wedge(1-s)}\operatorname{Tr}[P\wedge Q]$ and $\operatorname{Tr}[P\,!_s\,Q]\le\operatorname{Tr}[A^{1-s}B^s]$.
--
--   Differences from the source:
--   - encoding: trace-class operators and Tr on a separable Hilbert space; Tr of a real quantity → published IsModulusTraceClass and basisOperatorTrace (scalar field ℂ); real quantities as the real part of the trace; reason: the basis trace is the trace on trace-class operators and is basis independent; every trace compared is real; same instances
--   - encoding: spectral decompositions A = Σ a_i|u_i⟩⟨u_i|, B = Σ b_j|v_j⟩⟨v_j| defining the Nussbaum–Szkoła distributions (Definition 2.1) → arbitrary complete orthonormal eigenbases (HilbertBasis u, eigenvalues a with A u_i = a_i u_i, zero eigenvalues included), the statement holding for every choice; reason: every Nussbaum–Szkoła quantity used is independent of the choice of eigenbasis, and such eigenbases exist for positive trace-class operators; the paper quantifies over any decomposition
--   - encoding: Tr[P ∧ Q] and Tr[P !_s Q] for the diagonal operators P, Q of (21) → Σ_{(i,j)} min(P(i,j), Q(i,j)) and Σ_{(i,j)} P(i,j) !_s Q(i,j) with x !_s y = xy/(sx + (1−s)y) and 0 when xy = 0 (footnote 2); reason: P and Q are diagonal in the same basis, so the operator min and the harmonic mean act entrywise; same values for s ∈ (0,1)
--   - encoding: A ∧ B = (A + B − |A − B|)/2 (18) → opMin A B = (1/2)(A + B − CFC.abs (A − B)); reason: CFC.abs X is the positive square root of X†X, the operator modulus; same operator
--   - encoding: A^{1−s}, B^s → qPow A (1−s), qPow B s (CFC powers); reason: continuous functional calculus powers of positive operators; same operators for s ∈ (0,1)
-- source:
--   arXiv:2606.06246v1, Theorem 4.2, p. 10

import Mathlib
import Definitions.hex_2a.hex_00.Def_QAlgorithms_Papers_Independent_Next46_P02
import Definitions.hex_10.hex_74.Def_QChernoff_Trace_Power
import Definitions.hex_cf.hex_ef.Def_MultiQHT_Operators

open QAlgorithms.Papers.Independent.Next46.P02 QChernoff.Trace

/-!
Theorem 4.2 of H.-C. Cheng and P.-C. Liu, arXiv:2606.06246v1, p. 10 (harmonic-mean bound), for
trace-class `A, B ≥ 0` on a separable, possibly infinite-dimensional Hilbert space. `(P, Q)` are
the Nussbaum–Szkoła distributions (21) of arbitrary complete orthonormal eigenbases `(u, a)` of
`A` and `(v, b)` of `B`; `Tr[P ∧ Q] = Σ min(P, Q)`, `Tr[P !_s Q] = Σ P !_s Q = HM_s(A, B)`.
-/

namespace MultiQHT

/-- Theorem 4.2 (65): for every `s ∈ (0, 1)`,
`s ∧ (1 − s) · Tr[P ∧ Q] ≤ s ∧ (1 − s) · Tr[P !_s Q] ≤ Tr[A ∧ B] ≤ Tr[P !_s Q]`, and
`Tr[P !_s Q] ≤ Tr[P ∧ Q] / (s ∧ (1 − s))`, `Tr[P !_s Q] ≤ Tr[A^{1−s} B^s]`. -/
theorem theorem_4_2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (A B : H →L[ℂ] H) (hA : 0 ≤ A) (hAtr : IsModulusTraceClass A)
    (hB : 0 ≤ B) (hBtr : IsModulusTraceClass B)
    {ι κ : Type*} (u : HilbertBasis ι ℂ H) (a : ι → ℝ) (hu : IsEigenbasis A u a)
    (v : HilbertBasis κ ℂ H) (b : κ → ℝ) (hv : IsEigenbasis B v b)
    (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    -- (65a)
    min s (1 - s) * classicalMinErr (nsP a u v) (nsQ u b v) ≤
        min s (1 - s) * classicalHM s (nsP a u v) (nsQ u b v) ∧
    -- (65b)
    min s (1 - s) * classicalHM s (nsP a u v) (nsQ u b v) ≤
        (basisOperatorTrace (opMin A B)).re ∧
    -- (65c)
    (basisOperatorTrace (opMin A B)).re ≤ classicalHM s (nsP a u v) (nsQ u b v) ∧
    -- (65d)
    classicalHM s (nsP a u v) (nsQ u b v) ≤
        1 / min s (1 - s) * classicalMinErr (nsP a u v) (nsQ u b v) ∧
    -- (65e)
    classicalHM s (nsP a u v) (nsQ u b v) ≤
        (basisOperatorTrace (qPow A (1 - s) * qPow B s)).re := by sorry

end MultiQHT
