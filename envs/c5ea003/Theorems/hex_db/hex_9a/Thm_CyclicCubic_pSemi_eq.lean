-- Prove2me | Theorems.hex_db.hex_9a.Thm_CyclicCubic_pSemi_eq
-- name    : CyclicCubic.pSemi_eq
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T01:30:24.97737+00:00
-- url     : https://prove2.me/theorems/db9a155f-8324-4fae-95eb-f46539473934
-- title:
--   PSemi eq
-- statement:
--   Formal statement of `CyclicCubic.pSemi_eq` from the Aether Catalog (Applications). The mathematical content is given by the Lean statement below; a human-readable write-up is pending.
--
--   ```lean
--   theorem CyclicCubic.pSemi_eq(q : ZMod 7 × Fin 3) :
--       pSemi q = if (clsA q.1 ∧ q.2 = 0) ∨ (clsB q.1 ∧ q.2 = 1) then 1 / 9
--         else if (clsA q.1 ∧ q.2 = 2) ∨ (clsB q.1 ∧ q.2 = 0) then 1 / 18 else 0 := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Applications/CyclicCubicTypeChannel/Entropy.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Applications/CyclicCubicTypeChannel/Entropy.lean#L315

-- Thm stub generated from Applications/CyclicCubicTypeChannel/Entropy.lean
import Mathlib
import Definitions.hex_6b.hex_bd.Def_Applications_CyclicCubicTypeChannel_Entropy
import Definitions.hex_7e.hex_9d.Def_Applications_CyclicCubicTypeChannel_Splitting
import Definitions.hex_0a.hex_7a.Def_Applications_LabelEntropyDeficit
/-
# The cyclic-cubic type channel: full pinning, and its failure for semiprimes

## Context (FACT round-32 #3, "THE-CYCLIC-CUBIC-IS-FULLY-PINNED", paper 122)

`Applications.CyclicCubicTypeChannel.Splitting` proves the arithmetic law: an
unramified prime `p` has residue degree `1` in `K = ℚ(ζ₇ + ζ₇⁻¹)` iff
`p ≡ ±1 (mod 7)`, and residue degree `3` otherwise — **two types only**.

This file turns that law into an information channel and computes its capacity
exactly, in bits, using the Shannon-entropy functional of
`Applications.LabelEntropyDeficit`.  Modelling `p mod 7` as uniform on the six
invertible residues (Chebotarev/Dirichlet equidistribution), we prove:

* `CyclicCubic.H_typeMarginal` — the type entropy is exactly
  `H(T) = log₂ 3 − 2/3 = 0.918296…` bits (experiment: `0.9179`);
* `CyclicCubic.mutualInfo_residue_type` — `I(p mod 7 ; T) = log₂ 3 − 2/3`, i.e.
  `I = H(T)` **exactly**: the type is fully pinned by the residue
  (`CyclicCubic.full_pinning`), and the channel leaks nothing more
  (`CyclicCubic.pinning_saturates`, `I ≤ H(T)` with equality);
* `CyclicCubic.mutualInfo_semiprime` — for a *semiprime* `N = p·q` the residue
  `N mod 7` retains only `log₂ 3 − 10/9 = 0.473852…` bits about the unordered
  type pair (experiment: `0.4747`): pinning is destroyed by multiplication;
* `CyclicCubic.which_factor_information_zero` — the *ordered* type pair carries
  exactly the same information as the unordered one, so the residue reveals
  **0.0000** bits about *which* factor has which type; the underlying exact
  symmetry is `CyclicCubic.countOrd_swap`.

All entropies are computed in closed form; numerical bounds
(`CyclicCubic.H_typeMarginal_bounds`, `CyclicCubic.mutualInfo_semiprime_bounds`)
are derived from kernel-checked integer inequalities `2^1584 < 3^1000 < 2^1585`.
-/

open Finset LabelEntropy

open CyclicCubic

/-! ## Entropy of a finitely-valued distribution given in case form -/


variable {ι : Type*} [Fintype ι]





/-! ## Mutual information of a joint distribution -/


/-! ## Logarithm values -/












/-! ## Numerical bounds on `log₂ 3` -/



/-! ## The type map -/




/-! ## The single-prime channel `p mod 7 ⟶ type` -/

















/-! ## The semiprime channel `N = p·q mod 7 ⟶ unordered type pair` -/






instance (n : ZMod 7) : Decidable (clsB n) := by unfold clsB; infer_instance

theorem CyclicCubic.pSemi_eq(q : ZMod 7 × Fin 3) :
    pSemi q = if (clsA q.1 ∧ q.2 = 0) ∨ (clsB q.1 ∧ q.2 = 1) then 1 / 9
      else if (clsA q.1 ∧ q.2 = 2) ∨ (clsB q.1 ∧ q.2 = 0) then 1 / 18 else 0 := by sorry
