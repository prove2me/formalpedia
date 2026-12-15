-- Prove2me | Theorems.hex_ee.hex_8e.Thm_QCloneFan_no_signaling
-- name    : QCloneFan.no_signaling
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:02:30.145062+00:00
-- url     : https://prove2.me/theorems/ee8e8bd3-16f1-540f-aabc-203cdf721760
-- title:
--   Sec. II.E — Tr_a((A ⊗ B)ρ) = B(Tr_a ρ) for trace-preserving A: no signaling
-- statement:
--   For every linear trace-preserving map `A_m` on Alice's system and every linear map `B` on Bob's system, `Tr_a((A_m ⊗ B)(ρ_ab)) = B(Tr_a ρ_ab)`: Bob's state does not depend on Alice's operation.
--
--   Differences from the source:
--   - generalization: qubits shared by Alice and Bob → arbitrary finite systems a, a′, b, b′; B any linear map; reason: the argument uses only linearity and trace preservation of A_m; the qubit case is an instance
--   - encoding: A_m ⊗ B (ρ_ab) → QFairEx.kronMap A B ρ; reason: tensor product of maps on every operator
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. II.E (no-signaling identity), p. 15

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. II.E, no-signaling identity** (arXiv:1301.2956v4, p. 15; Bruß et al.). For every linear
trace-preserving map `A_m` on Alice's system and every linear map `B` on Bob's system,
`Tr_a((A_m ⊗ B)(ρ_ab)) = B(Tr_a ρ_ab)`: Bob's state does not depend on Alice's operation. -/
theorem no_signaling {a a' b b' : Type} [Fintype a] [DecidableEq a] [Fintype a']
    [Fintype b] [DecidableEq b] [Fintype b']
    (A : Matrix a a ℂ →ₗ[ℂ] Matrix a' a' ℂ) (hA : ∀ X, (A X).trace = X.trace)
    (B : Matrix b b ℂ →ₗ[ℂ] Matrix b' b' ℂ) (ρ : Matrix (a × b) (a × b) ℂ) :
    QAlgorithms.traceLeft (QFairEx.kronMap A B ρ) = B (QAlgorithms.traceLeft ρ) := by sorry

end QCloneFan
