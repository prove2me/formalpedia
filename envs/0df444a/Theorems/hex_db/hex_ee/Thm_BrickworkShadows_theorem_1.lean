-- Prove2me | Theorems.hex_db.hex_ee.Thm_BrickworkShadows_theorem_1
-- name    : BrickworkShadows.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:48:10.483623+00:00
-- url     : https://prove2.me/theorems/dbeec459-75ae-56b5-b892-359a2ff576a0
-- title:
--   Theorem 1 — brickwork frame operator: diagonal, $(v|S|v)=\Sigma_{pb}(n)$ or $\prod_{l\in\mathrm{part}_{BW}(v)}\Sigma_{ob}(2l+2)$ (corrected: open boundary, $v$ trivial on qubits $1$, $n$)
-- statement:
--   Let $S$ be the frame operator associated with one round of a two-local Haar brickwork circuit on $n=2M$ qubits with periodic or open boundary conditions in the second layer. Then $S$ is diagonal in the Pauli basis ($(u|S|v)=0$ for $u\neq v$), and for $v\in\mathbb F_2^{2n}$: $(v|S|v)=\Sigma_{pb}(n)$ if $\mathrm{part}_{BW}(v)=(n/2)$, and $(v|S|v)=\prod_{l\in\mathrm{part}_{BW}(v)}\Sigma_{ob}(2l+2)$ otherwise (Eq. (9)), with $\Sigma_{pb}$, $\Sigma_{ob}$ as in Eqs. (10), (11) and the empty product equal to $1$. For open boundary conditions the second case is stated for $v$ acting trivially on qubits $1$ and $n$; the printed formula fails for $v$ supported there (e.g. $n=4$, $W(v)=\mathbb 1\otimes\mathbb 1\otimes\mathbb 1\otimes X$: true value $1/5$, printed $1$).
--
--   Differences from the source:
--   - correction: open boundary conditions: the formula for every v ∈ F₂^{2n} → open boundary conditions: only v with wt(v)₁ = wt(v)_n = 0 (hypothesis β = periodic ∨ (wt v (firstQ M) = false ∧ wt v (lastQ M) = false)); reason: the printed open-boundary value is false when W(v) acts on qubit 1 or n, which the first layer scrambles but ṽ ignores: n = 4, W(v) = 1⊗1⊗1⊗X has ṽ = (0,0), printed value 1 (empty product), true value 1/5 (Monte Carlo 0.2013 with Haar bricks); excluded cases: open boundary with v supported on qubit 1 or n; the periodic case is unchanged (DISPROOF.md)
--   - reading: frame operator with effects E_{i,U} = U†|i⟩⟨i|U (Eq. (5)) → effects E_{i,U} = U|i⟩⟨i|U† with U = L_shift·L_align (the paper's D U₂ D† U₁), as in Eq. (17); reason: the paper evaluates (u|S|v) with Eq. (17), which uses U|i⟩⟨i|U†; with the literal Eq. (5) the periodic formula fails (n = 4, W(v) = 1⊗1⊗X⊗X gives 0.104, not Σ_pb(4) = 0.0528)
--   - encoding: n even, qubits 1,…,n (1-based), brick i of the second layer on (2i, 2i+1), n+1 ≡ 1 → n = 2M with [NeZero M], qubits Fin (2M) (0-based), brick j on (2j+1, (2j+2) mod 2M); part_BW(v) a Multiset ℕ; reason: Lean conventions; the same circuits and labels (the paper calls the order of part_BW(v) non-unique)
--   - encoding: independent Haar random two-qubit unitaries, E_U the expectation over the circuit → independent bricks with the published Haar probability measure haarU on U(4) (product measure brickMeasure), E_U a Bochner integral; frame elements are complex numbers, equated to real values; reason: Lean convention; the integrands are polynomial in the gate entries, hence integrable, and the values are real
-- source:
--   arXiv:2211.09835v2, Theorem 1, pp. 5-6

import Mathlib
import Definitions.hex_99.hex_18.Def_BrickworkShadows_FrameOperator
import Definitions.hex_b4.hex_19.Def_BrickworkShadows_SupportedBricks
import Definitions.hex_47.hex_de.Def_BrickworkShadows_ClosedForms

namespace BrickworkShadows

/-- arXiv:2211.09835v2, Theorem 1, pp. 5-6 (corrected: open boundary for `v` trivial on qubits 1 and
`n`). Let `S` be the frame operator of one round of a two-local Haar brickwork circuit on `n = 2M`
qubits with open or periodic boundary conditions in the second layer. Then `S` is diagonal in the
Pauli basis, and for `v ∈ F₂^{2n}`: `(v|S|v) = Σ_pb(n)` if `part_BW(v) = (n/2)`, and
`(v|S|v) = ∏_{l ∈ part_BW(v)} Σ_ob(2l + 2)` otherwise (Eq. (9), with `Σ_pb`, `Σ_ob` as in (10),
(11); the empty product is `1`). For open boundary conditions the second case is stated for `v`
with `wt(v)₁ = wt(v)_n = 0` (0-based qubits `0` and `2M − 1` here): the printed formula fails when
`W(v)` acts on an edge qubit (`n = 4`, `W(v) = 1⊗1⊗1⊗X`: true value `1/5`, printed `1`). -/
theorem theorem_1 (M : ℕ) [NeZero M] (β : Boundary) :
    (∀ u v : PauliLabel (2 * M), u ≠ v → bwFrameElem haarU4 β M u v = 0) ∧
    (∀ v : PauliLabel (2 * M), β = .periodic → partBW β M v = {M} →
      bwFrameElem haarU4 β M v v = (sigmaPB (2 * M) : ℂ)) ∧
    (∀ v : PauliLabel (2 * M), ¬ (β = .periodic ∧ partBW β M v = {M}) →
      (β = .periodic ∨ (wt v (firstQ M) = false ∧ wt v (lastQ M) = false)) →
      bwFrameElem haarU4 β M v v =
        ((((partBW β M v).map fun l => sigmaOB (2 * l + 2)).prod : ℝ) : ℂ)) := by sorry

end BrickworkShadows
