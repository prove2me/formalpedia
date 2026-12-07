-- Prove2me | Theorems.hex_ef.hex_1a.Thm_RestrictedDec_probe_scheme_adaptive_secure
-- name    : RestrictedDec.probe_scheme_adaptive_secure
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-11-08T12:56:37.467126+00:00
-- url     : https://prove2.me/theorems/ef1a28d8-ff4f-42b5-9a53-0126386206b3
-- title:
--   Proof of Corollary 2 — the probe scheme is in $\mathrm{Sec}^{ad}(q_S)$
-- statement:
--   Let $n$ be a public polynomial message length, $S_\lambda,T_\lambda$ uniformly computable coordinate sets, and $E$ an efficient IND-CCA2-secure scheme over $\{0,1\}^{n(\lambda)}$. Then the probe scheme built from $E$ is an efficient scheme over $\{0,1\}^{n(\lambda)}$, and
--
--   $$\text{probe scheme}\in\mathrm{Sec}^{ad}(q_S).$$
--
--   Every permitted $q_S$-query on a probe has a public, key-independent answer, queries on type-0 ciphertexts are answered with the CCA2 oracle of $E$, and the exact challenge is answered by its public common value.
--
--   Differences from the source:
--   - generalization: in the proof, S_λ ≠ ∅ and T_λ \ S_λ ≠ ∅ for all sufficiently large λ → no such hypothesis; reason: the construction's security does not use it; with it the statement is the paper's
--   - reading: n(λ) polynomially bounded → PolyParam n: polynomially bounded and 1^{n(λ)} computable from 1^λ in polynomial time; reason: p.13 assumes the common message space has efficiently found messages; the constructions need 0ⁿ, e_i, e_j
--   - encoding: S_λ, T_λ ⊆ [n(λ)] uniformly computable → UniformSets: S λ ⊆ {1, …, n λ} and its characteristic vector computed from 1^λ in polynomial time; reason: the paper's uniformity convention, §2.3 p.15
--   - reading: public-key encryption scheme over {0,1}^{n(λ)} → PKE with PKE.IsScheme n (polynomial-time algorithms, Dec into M_⊥); reason: App. A.1, p.29 and the efficiency of PKE schemes; kept apart from Sec
--   - reading: IND-CCA1 / IND-CCA2 → INDCCA1 = Sec^na(𝓕_id), INDCCA2 = Sec^ad(𝓕_id); reason: §2.2, p.14: the requirements coincide, including ordinary correctness
--   - reading: every PPT adversary → every uniform reactive machine with a polynomial-time step function and polynomial bounds on coins, state, moves and activations; reason: the paper's adversaries are uniform (p.15 'a single PPT attack', p.28 'a uniform adversary')
--   - encoding: probes (1, k) over the bits of a fixed, efficiently decodable encoding of sk_E → probe index k in unary; η(sk) = selfDelim sk followed by zeros; reason: a fixed encoding whose set of probes does not depend on the key
--   - encoding: positions i ∈ S_λ, j ∈ T_λ \ S_λ chosen where they exist → i, j = least element, default 0 with e_0 = 0ⁿ at the other λ; reason: asymptotic notions ignore the finitely many λ where the sets are empty; the witnesses stay single uniform schemes
--   - encoding: messages, keys, ciphertexts, pairs (β, c), positions in [n] → bit strings Str, (β, c) as β :: c, ⊥ as none, positions numbered from 1; reason: Lean convention; same instances
-- source:
--   Nguyen–Susilo, Between CPA and CCA: Security Hierarchies for Restricted Decryption, STOC 2027 submission (manuscript sha256 6aeac40c…), proof of Corollary 2, p.22

import Mathlib
import Definitions.hex_2e.hex_e7.Def_RestrictedDec_PolyParam
import Definitions.hex_0d.hex_dd.Def_RestrictedDec_UniformSets
import Definitions.hex_af.hex_fd.Def_RestrictedDec_PKE_IsScheme
import Definitions.hex_2b.hex_9f.Def_RestrictedDec_INDCCA2
import Definitions.hex_55.hex_25.Def_RestrictedDec_famObs
import Definitions.hex_41.hex_83.Def_RestrictedDec_qCoord
import Definitions.hex_21.hex_64.Def_RestrictedDec_probeScheme
open QAlgorithms.Complexity
set_option autoImplicit false

namespace RestrictedDec

/-- **The probe scheme is adaptively `q_S`-secure** (proof of Corollary 2, p.22). Let `n` be a
public polynomial message length, `S, T` uniformly computable coordinate sets, and `E` an
efficient IND-CCA2-secure scheme over `{0,1}^{n(λ)}`. Then the probe scheme built from `E` is an
efficient scheme over `{0,1}^{n(λ)}` and belongs to `Sec^ad(q_S)`.
Nguyen–Susilo, STOC 2027 submission (manuscript sha256 6aeac40c…), proof of Corollary 2, p.22
("Thus the modified scheme belongs to Secad(qS)."). -/
theorem probe_scheme_adaptive_secure (n : ℕ → ℕ) (hn : PolyParam n) (S T : ℕ → Finset ℕ)
    (hS : UniformSets n S) (hT : UniformSets n T) (E : PKE) (hE : E.IsScheme n)
    (hcca : INDCCA2 n E) :
    (probeScheme E n S T).IsScheme n ∧
      Sec .ad n (famObs (qCoord S)) (probeScheme E n S T) := by sorry

end RestrictedDec
