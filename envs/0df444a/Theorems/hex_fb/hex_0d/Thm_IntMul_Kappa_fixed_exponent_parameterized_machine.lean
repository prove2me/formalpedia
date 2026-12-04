-- Prove2me | Theorems.hex_fb.hex_0d.Thm_IntMul_Kappa_fixed_exponent_parameterized_machine
-- name    : IntMul.Kappa.fixed_exponent_parameterized_machine
-- status  : Proved
-- author  : @nirsi_math
-- created : 2026-12-01T00:02:05.368162+00:00
-- url     : https://prove2.me/theorems/fb0dae42-83bc-5997-85ce-95b6b20edc92
-- title:
--   Fixed-exponent multiplication by one parameterized interpreter (Theorem 5.1)
-- statement:
--   **Fixed-exponent multiplication by one parameterized interpreter.**
--
--   There is a deterministic finite-alphabet multitape Turing machine $U$ with a designated parameter tape $\tau$, distinct from the input and output tapes, such that:
--
--   1. For every binary parameter word $p$ and every $n\ge 1$, the machine $U$ with parameter $p$ multiplies every pair of $n$-bit integers within some finite number of steps.  The machine interprets $p$ as a candidate-program description; invalid or degenerate descriptions fall back to schoolbook multiplication, so correctness holds for every $p$.
--   2. For every $j\ge 1$ there is a parameter word $p_j$ and a constant $C_j>0$ such that, for all sufficiently large $n$ and all pairs of $n$-bit inputs, $U$ with parameter $p_j$ halts within
--   $$
--   C_j\,n\,(1+\log n)^{1/2+1/(j+2)}
--   $$
--   steps.
--
--   This is Theorem 5.1 of the November 24, 2026 OpenAI preprint *The logarithmic exponent of integer multiplication on tapes* with the exponent and template tuple carried on a tape, together with the fixed-interpreter paragraph of Section 6.2.  The machine $U$ is fixed; only the parameter word and the constant depend on $j$.  The parameterized formulation is what allows the scheduler of Section 6.3 to run the same physical interpreter on every candidate program.
--
--   **Formalization Note** The conclusion uses `IntMul.ParamMultipliesAt U paramTape p n T`, which measures halting time with the parameter word written on `paramTape`; the hypotheses `paramTape ≠ U.inTape` and `paramTape ≠ U.outTape` ensure that the parameter and the two operands occupy different tapes.
-- source:
--   OpenAI, *The logarithmic exponent of integer multiplication on tapes*, November 24, 2026, commit 92b516ef8e2abf66c3db7aa31438d3010bc7956f, Theorem 5.1 ('Multiplication at a fixed exponent'), p. 20, and Section 6.1 ('Constructing the candidate programs') and the interpreter paragraph of Section 6.2 ('A fixed interpreter can simulate each candidate with one coded work tape per head and one tape for the transition list'), pp. 27-29.  Lean development: lean/OAI/Computability/NearSquareRoot/FixedCandidate.lean (`assemble`) and Main.lean.  https://github.com/openai/math/tree/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026

import Definitions.hex_9c.hex_e8.Def_IntMul_ParamMachine

namespace IntMul.Kappa

/-- The fixed-exponent construction of Theorem 5.1 of the November 24, 2026
OpenAI preprint, with the exponent and template parameters carried on a
parameter tape.

One physical interpreter `U` is correct at every positive length for every
parameter word `p`; this is the interpreter paragraph of Section 6.2: a fixed
interpreter simulates a candidate program read from a coded work tape, and
degenerate or invalid descriptions fall back to schoolbook multiplication.
For every `j ≥ 1` some parameter word encodes the candidate program of
Section 6.1 for the target exponent `θ_j = 1/2 + 1/(j+2)`, and then the
worst-case time is eventually `C_j n (1 + log n)^{θ_j}`. -/
theorem fixed_exponent_parameterized_machine :
    ∃ (U : MultitapeTM) (paramTape : Fin U.k),
      paramTape ≠ U.inTape ∧ paramTape ≠ U.outTape ∧
      (∀ p : List Bool, ∀ n : ℕ, 1 ≤ n → ∃ T : ℝ,
        ParamMultipliesAt U paramTape p n T) ∧
      (∀ j : ℕ, 1 ≤ j → ∃ p : List Bool, ∃ C : ℝ, 0 < C ∧
        ∀ᶠ n : ℕ in Filter.atTop,
          ParamMultipliesAt U paramTape p n
            (C * (n : ℝ) * (1 + Real.log (n : ℝ)) ^
              ((1 / 2 : ℝ) + 1 / (j + 2)))) := by sorry

end IntMul.Kappa
