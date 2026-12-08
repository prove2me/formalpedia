-- Prove2me | Theorems.hex_f2.hex_94.Thm_ModularQMA_lemma_15
-- name    : ModularQMA.lemma_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:59.33842+00:00
-- url     : https://prove2.me/theorems/f294f795-3233-5668-8eec-9a3d7a5500b9
-- title:
--   Lemma 15: VSP for BB84 states from OSP, for any polynomial n
-- statement:
--   For every polynomial $n$: assuming OSP, there exists VSP (Definition 13) for the BB84 family $\{H^\theta|x\rangle\}_{x,\theta\in\{0,1\}^{n(\lambda)}}$ (correctness in trace distance $\mathrm{negl}(\lambda)$; simulation security with advantage $\le\varepsilon+\mathrm{negl}(\lambda)$).
--
--   Differences from the source:
--   - reading: advantage ≤ ε in the simulation games (Definitions 11, 13, 19) → advantage ≤ ε(λ) + negl(λ), the negligible function per adversary and distinguisher; reason: asymptotic reading; for every ε = 1/poly it is equivalent to ≤ ε for all large λ
--   - reading: ideal experiment: if b = 0, i = ⊥ and |ψ_i⟩ = 0 → the simulator's second stage receives |0…0⟩; reason: a zero vector would erase the aborting branch
--   - reading: assuming OSP (Definition 12) → an OSP protocol exists: PPT sender, QPT receiver, correctness as the expected squared norm E‖Π_b|s⟩|ψ⟩‖² = 1 − negl(λ), security against every QPT receiver with a final QPT measurement; reason: for t ∈ [0,1], 1 − t ≤ 1 − t² ≤ 2(1 − t), so the squared and unsquared expectations are equivalent
--   - encoding: ε = 1/poly(λ) given to the parties → ε(λ) = 1/q(λ) for a polynomial q ≥ 1; the parties receive k = q(λ) (in unary for machines); reason: same parameter regime
--   - encoding: QPT provers, PPT verifiers, interactive protocols, measurements and classical messages → provers are `Server`s (message register, private register with arbitrary initial state, one Clifford+T circuit per move); verifiers are programs (coins, uniform samples, classical or quantum messages, measured replies) or canonical verifiers run by one multi-stack machine; communication counts message and reply lengths; reason: standard equivalent model of quantum interactive protocols with deferred measurement; polynomial overhead only
-- source:
--   Bartusek, Liu, Malavolta, A Modular Approach to Succinct Arguments for QMA, arXiv:2606.10408v1, Lemma 15, p. 13

import Mathlib
import Definitions.hex_99.hex_f7.Def_ModularQMA_Primitives

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PromiseProblem PolyTimeComputable)

namespace ModularQMA

/-- **Lemma 15** (p. 13). Assuming OSP, there exists VSP (Definition 13) for the BB84 state family
`{H^θ|x⟩}_{x,θ ∈ {0,1}^{n(λ)}}`, for any polynomial `n(λ)`. -/
theorem lemma_15 (n : Polynomial ℕ) : OSPExists → VSPExists (bb84Family n.eval) := by sorry

end ModularQMA
