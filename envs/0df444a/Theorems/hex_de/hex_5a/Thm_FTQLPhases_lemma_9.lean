-- Prove2me | Theorems.hex_de.hex_5a.Thm_FTQLPhases_lemma_9
-- name    : FTQLPhases.lemma_9
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:01.150858+00:00
-- url     : https://prove2.me/theorems/de5a91df-a7a7-5f2d-a6b8-3fb6fadd178e
-- title:
--   Lemma 9 — $\mathrm{fail}(N\circ M)$ and $\mathrm{fail}(\bar N\circ\bar M)$ bound each other up to $\mathrm{fail}(N)+\mathrm{fail}(M)$
-- statement:
--   For a qudit stabilizer code ($d\ge2$) with recovery $R=\{R_\sigma\Pi^S_\sigma\}_\sigma$ whose corrections satisfy $\partial R^\dagger_\sigma=\sigma$ and $R_{-\sigma}=R^\dagger_\sigma$, and any general channel noise $N$ and $M$ (with their decompositions and Kraus representations),
--   $$\mathrm{fail}(N\circ M)\le\mathrm{fail}(N)+\mathrm{fail}(M)+\mathrm{fail}(\bar N\circ\bar M),\qquad \mathrm{fail}(\bar N\circ\bar M)\le\mathrm{fail}(N)+\mathrm{fail}(M)+\mathrm{fail}(N\circ M).\qquad(E28)$$
--
--   Differences from the source:
--   - encoding: fail, F_R and N̄ of general channel noise (Eqs. (E14)-(E22)) → computed from the decomposition and Kraus representations given as data; N ∘ M carries the product decomposition (E22); reason: the paper defines these quantities from the decomposition and Kraus operators (Eqs. (E4)-(E5))
--   - reading: corrections R_σ with R_{−σ} = R_σ† (Appendix E) → correction vectors with corr(−σ) = −corr(σ) and syndrome −σ, for every syndrome of a Pauli operator; phases dropped; reason: phases do not affect F_R (L_P ≠ I is a statement up to phase) or the channels R†_σ(·)R_σ
-- source:
--   C. V. Coane, S. Gu, A. Kubica, Fault Tolerant Quantum Phases of Matter, arXiv:2609.39879v1, Lemma 9, p. 35 (Appendix E, Eq. (E28))

import Mathlib
import Definitions.hex_10.hex_a3.Def_FTQLPhases_Basic
import Definitions.hex_cb.hex_0a.Def_FTQLPhases_Noise
import Definitions.hex_da.hex_39.Def_FTQLPhases_Stabilizer

/-!
Coane, Gu, Kubica, arXiv:2609.39879v1, Lemma 9, p. 35 (Appendix E, Eq. (E28)).
`fail` and `N̄` are taken relative to the given decomposition and Kraus representations (data of
`KDecomp`); `N ∘ M` carries the product decomposition (E22); the recovery measures all generators
(`sel = id`) and applies the chosen corrections, with `∂R†_σ = σ` and `R_{−σ} = R_σ†` (up to
phase) for every syndrome of a Pauli operator (Appendix E).
-/

open Matrix

namespace FTQLPhases

/-- **Lemma 9.** For any general channel noise `N` and `M`,
`fail(N ∘ M) ≤ fail(N) + fail(M) + fail(N̄ ∘ M̄)` and
`fail(N̄ ∘ M̄) ≤ fail(N) + fail(M) + fail(N ∘ M)`. -/
theorem lemma_9 {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (Cd : StabCode V d) (hCd : Cd.IsStabilizer) (corr : Syn Cd.m d → PauliVec V d)
    (hcorr : ∀ w : PauliVec V d, Cd.synd id (corr (Cd.synd id w)) = -Cd.synd id w ∧
      corr (-Cd.synd id w) = -corr (Cd.synd id w))
    (N M : KDecomp V d) (hN : N.IsValid) (hM : M.IsValid) :
    Cd.fail id corr (N.comp M) ≤ Cd.fail id corr N + Cd.fail id corr M +
        Cd.fail id corr ((Cd.bar id corr N).comp (Cd.bar id corr M)) ∧
    Cd.fail id corr ((Cd.bar id corr N).comp (Cd.bar id corr M)) ≤
        Cd.fail id corr N + Cd.fail id corr M + Cd.fail id corr (N.comp M) := by sorry

end FTQLPhases
