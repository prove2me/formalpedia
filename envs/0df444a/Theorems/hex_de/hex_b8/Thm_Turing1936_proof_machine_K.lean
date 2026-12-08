-- Prove2me | Theorems.hex_de.hex_b8.Thm_Turing1936_proof_machine_K
-- name    : Turing1936.proof_machine_K
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:01.662437+00:00
-- url     : https://prove2.me/theorems/deb8aa43-ea3c-5f8a-9793-1a82ea5ff130
-- title:
--   The machine 𝒦 (§9 II) — an automatic machine finds all provable formulae of the functional calculus
-- statement:
--   With the systematic finite notation of formulae fixed in `Turing1936.Calculus`, there is an automatic machine $\mathcal K$ which, started on a blank tape, writes down (separated by `:`) a list of formulae containing every provable formula of the restricted functional calculus and only provable formulae.
--
--   Differences from the source:
--   - reading: a-machine of §§1–2 (tape, scanned square, table; 'prints') → table in standard form (N1)–(N3) as a list of lines qᵢSⱼSₖXqₘ (at most one per (qᵢ,Sⱼ)), tape squares indexed by ℕ, start on square 0 in q₁, a missing line or a left move on square 0 is no possible move, a line prints Sₖ only when Sₖ ≠ Sⱼ; reason: §5 puts every table in this form and writes 'no printing' as PSⱼ; §11 numbers the squares u, u′, u″, … from the start square; the paper never fixes the tape's left end
--   - reading: provable in the restricted functional calculus 𝔎 (Hilbert–Ackermann 1931, ch. 3) → Provable: tautology instances, H–A axioms (e) (x)A→A(y) and (f) A(y)→(∃x)A, modus ponens, rules (γ); formulas over predicate variables of every arity, no equality or function symbols, free variables allowed; reason: same provable formulae as H–A's calculus (both are complete for first-order logic without equality); H–A's substitution rules are admissible for the schematic axioms
--   - encoding: a formula supplied to a machine 'in a systematic notation with a finite number of symbols' (§9 II) → Formula.code: Polish notation over the letters x ′ P ) − & ∨ → ∀ ∃, on the §7 input tape; reason: the paper fixes no notation; any two systematic notations are translated into each other by a machine
--   - reading: '𝒦 will find all the provable formulae of the calculus' → ListsExactly: every completed written word is the notation of a provable formula, and every provable formula's notation is eventually written; reason: footnote 8: the machine carries out successively proof 1, proof 2, …
-- source:
--   Turing, Proc. London Math. Soc. (2) 42, A machine that finds all provable formulae of the functional calculus (§9 II), p. 252

import Mathlib
import Definitions.hex_bf.hex_39.Def_Turing1936_Calculus

/-!
# Turing (1936/37): `Turing1936.proof_machine_K`

A. M. Turing, *On computable numbers, with an application to the Entscheidungsproblem*,
Proc. London Math. Soc. (2) 42 (1937) 230–265; *A Correction*, (2) 43 (1937) 544–546.
-/

namespace Turing1936

/-- A machine that finds all provable formulae of the functional calculus (§9 II, p. 252): with the
systematic finite notation `Formula.code`, there is an automatic machine `𝒦` which, started on
a blank tape, writes down a list of formulae (separated by `:`) that contains every provable
formula of `𝔎` and only provable formulae. -/
theorem proof_machine_K :
    ∃ K : Machine, ListsExactly K Provable := by sorry

end Turing1936
