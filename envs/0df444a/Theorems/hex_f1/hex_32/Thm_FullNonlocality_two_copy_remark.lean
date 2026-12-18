-- Prove2me | Theorems.hex_f1.hex_32.Thm_FullNonlocality_two_copy_remark
-- name    : FullNonlocality.two_copy_remark
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:46:33.298778+00:00
-- url     : https://prove2.me/theorems/f132c2c6-2bdf-5212-b4f5-8ae9c1ae2001
-- title:
--   Two-copy remark — $(\sqrt p|00\rangle+\sqrt{1-p}|11\rangle)^{\otimes2}$ is fully nonlocal for $1/2\le p\le1-\sqrt{1/2-\sqrt{3/32}}\approx0.560$
-- statement:
--   For $1/2\le p\le1-\sqrt{1/2-\sqrt{3/32}}$ $(\approx0.560)$, two copies $(\sqrt p\,|00\rangle+\sqrt{1-p}\,|11\rangle)^{\otimes2}$ of the two-qubit state, with Alice holding both A-qubits and Bob both B-qubits, form a fully nonlocal state. (As a single state in dimension $d=4$ it has $\lambda_{\max}=p^2$ and $\lambda_{\min}=(1-p)^2$.)
--
--   Differences from the source:
--   - encoding: |ψ⟩^{⊗2}_{AB} seen as one state in dimension d = 4 → the 2-copy vector on (Fin 2 → Fin 2) × (Fin 2 → Fin 2) with entries ψ(i_0, j_0) ψ(i_1, j_1); reason: Lean convention for the grouping of tensor factors; the d = 4 identification is part of the proof, not of the claim
-- source:
--   Renner, Lobo, Konderak, Augusiak, Acín, arXiv:2604.26605v1, Two-copy remark (Sec. V, after Result 2), p. 7

import Mathlib
import Definitions.hex_81.hex_76.Def_FullNonlocality_QuantumBehaviour
import Definitions.hex_f6.hex_58.Def_FullNonlocality_Schmidt

set_option autoImplicit false

namespace FullNonlocality

/-- Two-copy remark (arXiv:2604.26605v1, Sec. V, after Result 2, p. 7): two copies
`(√p |00⟩ + √(1 − p) |11⟩)^{⊗2}` (Alice holding both A-qubits) are fully nonlocal for
`1/2 ≤ p ≤ 1 − √(1/2 − √(3/32))` (`≈ 0.560`). -/
theorem two_copy_remark (p : ℝ) (hp : 1 / 2 ≤ p)
    (hp' : p ≤ 1 - Real.sqrt (1 / 2 - Real.sqrt (3 / 32))) :
    IsFullyNonlocalState (pureState (tensorPowBipartite (qubitState p) 2)) := by sorry

end FullNonlocality
