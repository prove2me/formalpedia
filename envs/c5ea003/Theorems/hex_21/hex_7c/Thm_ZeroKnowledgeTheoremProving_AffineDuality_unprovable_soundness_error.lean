-- Prove2me | Theorems.hex_21.hex_7c.Thm_ZeroKnowledgeTheoremProving_AffineDuality_unprovable_soundness_error
-- name    : ZeroKnowledgeTheoremProving.AffineDuality.unprovable_soundness_error
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T02:10:12.769909+00:00
-- url     : https://prove2.me/theorems/217cea3e-53b5-497b-a73e-8afd2202809f
-- title:
--   Unprovability is exponentially hard to fake.
-- statement:
--   **Unprovability is exponentially hard to fake.** If the theorem has no proof
--   in the formal system at all, then a committed prover survives `n` parallel
--   rounds with probability at most `(1/2) ^ n`. Combined with
--   `zk_provability_transfer`, the protocol transmits exactly one bit — "`thm` is
--   provable" — and nothing else.
--
--   ```lean
--   theorem ZeroKnowledgeTheoremProving.AffineDuality.unprovable_soundness_error[Fintype G] (C : ProvabilityCompilation G H Thm Prf)
--       (hunprov : ¬ ∃ p, C.Checks C.thm p) (n : ℕ) (P : ParallelProver G H n) :
--       ((cheatSet C.stmt n P).card : ℚ) / (Finset.univ : Finset (Fin n → Bool)).card
--         ≤ (1 / 2) ^ n := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Applications/ZeroKnowledgeTheoremProving/ProvabilityAmplification.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Applications/ZeroKnowledgeTheoremProving/ProvabilityAmplification.lean#L351

-- Thm stub generated from Applications/ZeroKnowledgeTheoremProving/ProvabilityAmplification.lean
import Mathlib
import Definitions.hex_e3.hex_4c.Def_Applications_ZeroKnowledgeTheoremProving_AffineDuality
import Definitions.hex_ab.hex_ec.Def_Applications_ZeroKnowledgeTheoremProving_ProvabilityAmplification

/-!
# Zero-Knowledge Provability: Amplification, Support Geometry and Proof Transfer

This file continues the affine Σ-protocol theory of
`Applications.ZeroKnowledgeTheoremProving.AffineDuality`, where the two
directions of one affine law were shown to give *privacy* (translating a random
tape by the witness is a measure-preserving permutation) and *extraction*
(subtracting two accepting responses at one commitment recovers a witness).

Here we push that duality into three genuinely new layers.

1. **Support geometry.** The real execution of the protocol does not merely have
   the same multiset of transcripts as the simulator; that common multiset is
   *exactly* the set of accepting transcripts with the given challenge, each
   occurring with multiplicity one (`real_support_eq_accepting`,
   `real_count_le_one`). So the verifier's view is a *uniform* distribution on
   a set defined by the public verification equation alone.

2. **Soundness amplification (counting).** If the public statement has no
   witness, then for any fixed commitment vector a cheating prover can answer at
   *most one* challenge vector out of `2 ^ n` (`cheatSet_card_le_one`), giving a
   quantitative soundness error `≤ (1/2)^n` (`soundness_error_le`), while an
   honest prover holding a witness answers *all* `2 ^ n` of them
   (`honest_cheatSet_eq_univ`). The resulting dichotomy
   (`amplified_soundness_dichotomy`) is exponentially sharp: the accepting set
   jumps from cardinality `≤ 1` to cardinality `2 ^ n`.

3. **Provability transfer.** Packaging a formal proof system (a checking
   relation `Checks : Thm → Prf → Prop`) into the group-theoretic statement via
   an encoding turns the Σ-protocol into a zero-knowledge proof *of provability*:
   the verifier becomes convinced that `∃ p, Checks T p` (`zk_convinces_provable`)
   although its entire view is produced by a simulator that never sees a proof,
   and is literally identical for any two proofs of `T`
   (`zk_provability_transfer`).

The cross-domain bridge is: a finite abelian group acting by translation
(algebra) controls a counting/measure statement on transcript multisets
(combinatorics/probability), which in turn certifies a purely logical statement
about a proof system (logic).
-/

open ZeroKnowledgeTheoremProving.AffineDuality

open Finset

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-! ## 1. Support geometry of the verifier's view -/






/-! ## 2. Kernel-coset structure of the witness set -/




/-! ## 3. Soundness amplification over `n` parallel rounds -/


variable (s : Statement (G := G) (H := H)) (n : ℕ)












/-! ## 4. Zero-knowledge proofs of provability -/


variable {Thm Prf : Type*}





open scoped Classical in

theorem ZeroKnowledgeTheoremProving.AffineDuality.unprovable_soundness_error[Fintype G] (C : ProvabilityCompilation G H Thm Prf)
    (hunprov : ¬ ∃ p, C.Checks C.thm p) (n : ℕ) (P : ParallelProver G H n) :
    ((cheatSet C.stmt n P).card : ℚ) / (Finset.univ : Finset (Fin n → Bool)).card
      ≤ (1 / 2) ^ n := by sorry
