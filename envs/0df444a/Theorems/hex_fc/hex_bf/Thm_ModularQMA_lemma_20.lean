-- Prove2me | Theorems.hex_fc.hex_bf.Thm_ModularQMA_lemma_20
-- name    : ModularQMA.lemma_20
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:02.408324+00:00
-- url     : https://prove2.me/theorems/fcbf30c9-6c4d-594f-9fee-469158ff6ea5
-- title:
--   Lemma 20: assuming OWFs, random-input committed SFS implies chosen-input committed SFS (corrected: Definition 19 typos)
-- statement:
--   Assuming quantum-secure one-way functions, for every deterministic, efficient, collision-resistant commitment function $\mathrm{Com}$: if a random-input committed SFS for $\mathrm{Com}$ (Definition 19) exists, then a chosen-input committed SFS for $\mathrm{Com}$ exists (the verifier has an input $x$, chosen in the security game by the environment, and the functionality outputs $f(x,y)$; same correctness, security and efficiency).
--
--   Differences from the source:
--   - reading: chosen-input committed SFS ("the same security guarantees") → Definition 19 with a verifier input x (chosen by the environment in the security game), correctness |x⟩⟨x| ⊗ |f(x,y)⟩⟨f(x,y)| and ideal output f(x, y); reason: p. 19 defines it only in words
--   - reading: a commitment Com (Definition 19: deterministic, collision resistant) → for every deterministic efficient collision-resistant keyed commitment function with public key; reason: p. 18: "We assume that the commitment is deterministic and satisfies collision-resistance"
--   - correction: Definition 19: "sample x ← X"; Exp_REAL[A, ε, ρ, y], Exp_IDEAL[Sim, ε, ρ, y] → x uniform in {0,1}^n; the games Exp_REAL[E, A, ε], Exp_IDEAL[E, Sim, ε] as defined; reason: typos: X is not defined; the games are defined with these arguments (p. 18)
--   - reading: advantage ≤ ε in the simulation games (Definitions 11, 13, 19) → advantage ≤ ε(λ) + negl(λ), the negligible function per adversary and distinguisher; reason: asymptotic reading; for every ε = 1/poly it is equivalent to ≤ ε for all large λ
--   - reading: assuming one-way functions → a polynomial-time function that every non-uniform QPT inverter inverts with negligible probability; reason: quantum security, as everywhere in the paper
--   - encoding: a fixed bivariate polynomial p(λ, 1/ε) → a fixed univariate polynomial evaluated at λ + 1/ε; reason: each bounds the other up to a fixed polynomial
--   - encoding: ε = 1/poly(λ) given to the parties → ε(λ) = 1/q(λ) for a polynomial q ≥ 1; the parties receive k = q(λ) (in unary for machines); reason: same parameter regime
--   - encoding: QPT provers, PPT verifiers, interactive protocols, measurements and classical messages → provers are `Server`s (message register, private register with arbitrary initial state, one Clifford+T circuit per move); verifiers are programs (coins, uniform samples, classical or quantum messages, measured replies) or canonical verifiers run by one multi-stack machine; communication counts message and reply lengths; reason: standard equivalent model of quantum interactive protocols with deferred measurement; polynomial overhead only
-- source:
--   Bartusek, Liu, Malavolta, A Modular Approach to Succinct Arguments for QMA, arXiv:2606.10408v1, Lemma 20, p. 19

import Mathlib
import Definitions.hex_3e.hex_8b.Def_ModularQMA_SFS

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PromiseProblem PolyTimeComputable)

namespace ModularQMA

/-- **Lemma 20** (p. 19, random-input implies chosen-input committed SFS). Assuming one-way
functions, for every deterministic collision-resistant commitment `Com`, the existence of a
random-input committed SFS for `Com` (Definition 19) implies the existence of a chosen-input
committed SFS for `Com`. -/
theorem lemma_20 : OWFExists → ∀ Com : ComFn, Com.IsCR →
    CommittedSFSExists Com false → CommittedSFSExists Com true := by sorry

end ModularQMA
