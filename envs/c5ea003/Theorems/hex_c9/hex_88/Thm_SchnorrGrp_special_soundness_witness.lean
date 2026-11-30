-- Prove2me | Theorems.hex_c9.hex_88.Thm_SchnorrGrp_special_soundness_witness
-- name    : SchnorrGrp.special_soundness_witness
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-12T02:59:51.587881+00:00
-- url     : https://prove2.me/theorems/c98813cc-b1be-405a-9392-a37389aa2f20
-- title:
--   Knowledge soundness / special soundness.
-- statement:
--   **Knowledge soundness / special soundness.** Two accepting transcripts sharing the
--   commitment `a` and having distinct challenges produce, via `extract`, a genuine discrete
--   logarithm of the public key — no secret is assumed to exist beforehand.
--
--   ```lean
--   theorem SchnorrGrp.special_soundness_witness[Fact q.Prime] {g pub : G} (hg : g ^ q = 1)
--       (hpub : pub ^ q = 1) (a : G) (c₁ z₁ c₂ z₂ : ZMod q)
--       (h₁ : Accepts g pub ⟨a, c₁, z₁⟩) (h₂ : Accepts g pub ⟨a, c₂, z₂⟩) (hc : c₁ ≠ c₂) :
--       gexp g (extract c₁ z₁ c₂ z₂) = pub := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Cryptography/ZeroKnowledge/SchnorrGroupProtocol.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Cryptography/ZeroKnowledge/SchnorrGroupProtocol.lean#L146

-- Thm stub generated from Cryptography/ZeroKnowledge/SchnorrGroupProtocol.lean
import Mathlib
import Definitions.hex_aa.hex_67.Def_Cryptography_ZeroKnowledge_SchnorrGroupProtocol
/-
Copyright (c) 2026 Harmonic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# The Schnorr identification Σ-protocol in a genuine cyclic group

The catalog already contains an *additive* model of Schnorr (`Cryptography.SchnorrIdentification`
and the files in `Cryptography/ZeroKnowledge/`), where the "group" is the field `ZMod p`,
"scalar multiplication" is field multiplication and the public key of `x` is `x * g`.  That
model is algebraically convenient but it hides the actual group-theoretic content of the
protocol: in the real scheme the prover works in a cyclic group `G` of prime order `q`, the
commitment is `g ^ r`, the public key is `g ^ x`, and verification reads `g ^ z = a * pub ^ c`
with the exponents living in `ZMod q` while the group operation lives in `G`.

This file develops that faithful multiplicative model:

* `gexp h e = h ^ e.val` is exponentiation of a group element by a `ZMod q` scalar; it is
  well defined as a homomorphism precisely on the `q`-torsion (`h ^ q = 1`), which is the
  standing hypothesis throughout.
* `SchnorrGrp.Accepts g pub T` is the verification equation `g ^ z = a * pub ^ c`.

## Main results

* `gexp_add`, `gexp_mul`, `gexp_sub`, `gexp_injective` — the exponentiation API.
* `completeness` — the honest prover `(g ^ r, c, r + c * x)` is always accepted.
* `special_soundness_witness` — two accepting transcripts sharing a commitment with distinct
  challenges yield a genuine discrete logarithm of an *arbitrary* public key `pub`
  (only `pub ^ q = 1` is needed), i.e. knowledge soundness with extractor
  `(z₁ - z₂) * (c₁ - c₂)⁻¹`.
* `special_soundness_eq_witness` — specialised to `pub = g ^ x`, the extractor returns `x`.
* `simulate_accepts`, `honest_eq_simulate`, `hvzk_equiv`, `hvzk_pmf` — perfect
  honest-verifier zero knowledge: the simulator's output is accepting, matches the honest
  transcript under an explicit bijection of the randomness, and induces *literally the same
  distribution* as the honest prover (equality of `PMF`s).
* `accepting_challenges_card_le_one`, `soundness_error_le` — the quantitative soundness
  error: a commitment/response pair fixed in advance is accepted for at most one challenge,
  so a cheating prover succeeds with probability at most `1 / q`.
-/

open SchnorrGrp

variable {G : Type*} [CommGroup G] {q : ℕ}

/-! ### Exponentiation by a `ZMod q` scalar -/














/-! ### The protocol -/

theorem SchnorrGrp.special_soundness_witness[Fact q.Prime] {g pub : G} (hg : g ^ q = 1)
    (hpub : pub ^ q = 1) (a : G) (c₁ z₁ c₂ z₂ : ZMod q)
    (h₁ : Accepts g pub ⟨a, c₁, z₁⟩) (h₂ : Accepts g pub ⟨a, c₂, z₂⟩) (hc : c₁ ≠ c₂) :
    gexp g (extract c₁ z₁ c₂ z₂) = pub := by sorry
