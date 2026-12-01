-- Prove2me | Theorems.hex_de.hex_3c.Thm_QFairEx_lemma_6_11
-- name    : QFairEx.lemma_6_11
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-30T19:16:39.246686+00:00
-- url     : https://prove2.me/theorems/de3c8247-9cf9-5093-b787-af48b5f985be
-- title:
--   Lemma 6.11 — perfect correctness of the fair-exchange protocol
-- statement:
--   **Lemma 6.11 (Perfect correctness).** "Under the resource assumption of Section 6.1, Protocol 6.10 satisfies the perfect-correctness clause of Definition 5.2."
--
--   **Formal statement.** Let $\mathsf{QECC}$ be a code satisfying Definition 3.16 for $\kappa$ and $\mathsf{Ver}_0,\mathsf{Ver}_1$ well-formed compiled circuits that implement the projective verifications $\{\Pi_0,I-\Pi_0\}$, $\{\Pi_1,I-\Pi_1\}$ in the sense of Lemma 6.5. For every finite reference register $E$ and every joint state $\rho_{I_0I_1E}$, let $p_{acc}=\mathrm{tr}\big[(\Pi_0\otimes\Pi_1\otimes I)\rho\big]$. When all parties follow $\Pi_{FE}$:
--   - both parties accept with probability at least $p_{acc}$;
--   - conditioned on acceptance, the joint state of the two quantum outputs and $E$ equals the residual state $(\Pi_0\otimes\Pi_1\otimes I)\rho(\Pi_0\otimes\Pi_1\otimes I)/p_{acc}$, with $P_0$ holding the residual of $I_1$ and $P_1$ holding the residual of $I_0$.
--
--   Formally, with $\mathrm{acc}$ the subnormalized state of the honest execution on the branch where both parties accept and $\mathrm{res}$ the subnormalized residual with the two registers exchanged: $\mathrm{tr}(\mathrm{res})\le\mathrm{tr}(\mathrm{acc})$ and $\mathrm{tr}(\mathrm{res})\cdot\mathrm{acc}=\mathrm{tr}(\mathrm{acc})\cdot\mathrm{res}$.
-- source:
--   Chung, Lee, Raizes, Thyagarajan, Quantum Fair Exchange, STOC 2027 submission (manuscript of 2026-11-02, sha256 0099b883…), Lemma 6.11 (p.43); Definition 5.2, correctness clause (pp.31–32); Protocol 6.10 (pp.42–43)

import Mathlib
import Definitions.hex_83.hex_19.Def_QFairEx_FairExchange
import Definitions.hex_5e.hex_74.Def_QFairEx_IdealWorld

namespace QFairEx

theorem lemma_6_11 (κ : ℕ) (Q : Code) (hQ : Q.IsValid κ) (n : Bool → ℕ)
    (V : (p : Bool) → CompiledCircuit (n p)) (hV : ∀ p, (V p).WellFormed)
    (Ver : VerifierPair (n false) (n true)) (hVer : Ver.IsValid)
    (h0 : (V false).Implements Ver.proj0) (h1 : (V true).Implements Ver.proj1) :
    (fairExchange κ Q V).PerfectlyCorrect Ver := by sorry

end QFairEx
