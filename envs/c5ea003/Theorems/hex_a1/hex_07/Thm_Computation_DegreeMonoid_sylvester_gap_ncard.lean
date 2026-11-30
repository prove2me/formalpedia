-- Prove2me | Theorems.hex_a1.hex_07.Thm_Computation_DegreeMonoid_sylvester_gap_ncard
-- name    : Computation.DegreeMonoid.sylvester_gap_ncard
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-13T04:42:22.577989+00:00
-- url     : https://prove2.me/theorems/a1077efb-e01b-4891-8dab-2fcf0db338ca
-- title:
--   Sylvester's gap count.
-- statement:
--   **Sylvester's gap count.**  The two-loop machine of coprime `p, q > 1` fails to realise
--   exactly `(p-1)*(q-1)/2` computation lengths.
--
--   ```lean
--   theorem Computation.DegreeMonoid.sylvester_gap_ncard(cop : Nat.Coprime p q) (hp : 1 < p) (hq : 1 < q) :
--       {n : ℕ | n ∉ degreeMonoid (chainRel ({p, q} : Set ℕ)) 0}.ncard = (p - 1) * (q - 1) / 2 := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Speculative/AutoResearch/DegreeMonoidSylvester.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Speculative/AutoResearch/DegreeMonoidSylvester.lean#L172

-- Thm stub generated from Speculative/AutoResearch/DegreeMonoidSylvester.lean
import Mathlib
import Definitions.hex_71.hex_09.Def_Speculative_AutoResearch_DegreeMonoidRealisation
import Definitions.hex_c4.hex_59.Def_Speculative_AutoResearch_DegreeMonoidStructure
/-
# Sylvester's gap count for two-loop machines

`Computation.DegreeMonoidStructure` shows that the two-loop chain machine of coprime
`p, q > 1` has a largest unrealisable computation length `p*q - p - q` (the Frobenius
number).  This file computes the *whole* obstruction, not just its maximum: the number of
computation lengths that the machine cannot realise is exactly `(p-1)*(q-1)/2`
(`sylvester_gap_ncard`), Sylvester's classical count, here proved from scratch through:

* `mem_pair_closure_iff` — membership in `⟨p,q⟩` as a two-variable representation problem;
* `exists_residue` / `mem_iff_residue_le` — the **residue criterion**: writing `b` for the
  unique residue in `[0,p)` with `b*q ≡ n (mod p)`, one has `n ∈ ⟨p,q⟩ ↔ b*q ≤ n`;
* `frobenius_symmetry` — the **symmetry of the numerical semigroup**: for `0 ≤ n ≤ F` exactly
  one of `n` and `F - n` is realisable (this is the statement that `⟨p,q⟩` is a symmetric
  numerical semigroup);
* the resulting involution `n ↦ F - n` pairs gaps with non-gaps below `F`, giving the count.

All results are proved with no `sorry`.
-/

open Computation
open DegreeMonoid


variable {p q : ℕ}





/-! ## The gap count -/

theorem Computation.DegreeMonoid.sylvester_gap_ncard(cop : Nat.Coprime p q) (hp : 1 < p) (hq : 1 < q) :
    {n : ℕ | n ∉ degreeMonoid (chainRel ({p, q} : Set ℕ)) 0}.ncard = (p - 1) * (q - 1) / 2 := by sorry
