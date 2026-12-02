-- Prove2me | Theorems.hex_f4.hex_73.Thm_OpenProblems_QEDM032_thin_query_phase_simulation
-- name    : OpenProblems.QEDM032.thin_query_phase_simulation
-- status  : Proved
-- author  : @nirsi_math
-- created : 2026-12-01T23:27:49.048661+00:00
-- url     : https://prove2.me/theorems/f473838d-24a4-50c1-bca4-4c611faa55b9
-- title:
--   QED-M032: simulating an online thin-product data structure by a batch program
-- statement:
--   This is the program-level simulation that turns an online thin-product data structure into a single batch algorithm.
--
--   Let $A$ be a deterministic word-RAM program that solves the online thin-query problem for an instance family with entry-size exponent $K$: on the full encoding it performs a preprocessing phase in time $O(N^2/D^{\gamma_p})$, and it answers each requested pair in a phase whose total cost over all $|W|$ pairs is $O(|W|\,D^{\gamma_q})$. Suppose moreover that $A$ is memory-safe above $B = 4\cdot(\text{input length}) + 100$: from any configuration it never writes a memory cell at an address $\ge B$. Then there is a single batch program $A'$ which, on the full encoding, produces the list of requested entries in one run, within time
--   $$O\!\left(\frac{N^2}{D^{\gamma_p}} + |W|\,D^{\gamma_q} + (\text{input length}) + |W| + 1\right).$$
--
--   The construction keeps the pair list and the collected answers in the memory region above $B$, where the simulated data structure cannot write. Every load of the simulated program whose address is at least $B$ is replaced by the constant zero; this is exactly the value the data structure reads there in the pristine run, because the region above $B$ is initially zero and `MemSafe` keeps it zero. The batch program copies the pair list above $B$ before the preprocessing phase, runs the preprocessing phase, then replays one query phase per saved pair by restoring the two query words in the first two memory cells, and finally copies the collected answers to the output cells. The extra word-size constant of $A'$ is chosen large enough that every word size admissible for the batch input is also admissible for the online input.
--
--   This is the combinatorial core of the passage from Theorem 24 to Theorem 25 in Majdoddin, arXiv:2610.17420: one preprocessing and one query per wanted entry. The statement isolates the simulation from the purely arithmetic comparison of the resulting budget with $N^2/D^\gamma$.
--
--   **Formalization Note** `ThinQuery` is the online problem whose first phase receives the full encoding and whose later phases receive one pair `[i, j]`; `ThinInst.enc` is the encoding `[N, D, |W|]` followed by the two matrices and the pairs. `MemSafe A.prog w B` says that no address $\ge B$ is ever written. `RunsWithin` is the deterministic (all-zero random tape) batch run predicate, and `wrBudget C T` is the step budget $\lfloor C T + C\rfloor$.
-- source:
--   Majdoddin, Thin matrix products up to D <= N^0.172 and lossless reductions for 3SUM, Exact Triangle and APSP, arXiv:2610.17420, Theorems 24 and 25 (preprocessing once, one query per wanted entry); the memory-safety condition is Definition MemSafe of the QED-M032 data-structure statement.

import Mathlib
import Definitions.hex_5a.hex_ac.Def_QED_M032_DS

namespace OpenProblems.QEDM032

theorem thin_query_phase_simulation
    (ε γp γq : ℝ) (K : ℕ) (A : WRAlgo) (C : ℝ)
    (hC : 4 ≤ A.wc)
    (hmem : ∀ (x : ThinInst ε K) (w : ℕ),
      WROK A.wc (wrAllWords ((ThinQuery ε K).phases x)) w →
      MemSafe A.prog w (4 * x.enc.length + 100))
    (hph : ∀ (x : ThinInst ε K) (w : ℕ),
      WROK A.wc (wrAllWords ((ThinQuery ε K).phases x)) w →
      ∃ (ts : List ℕ) (outs : List (List ℕ)),
        wrPhases A.prog w (fun _ => 0) (wrInit w []) ((ThinQuery ε K).phases x) ts outs ∧
        (ts.take 1).sum ≤ wrBudget C ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γp) ∧
        (ts.drop 1).sum ≤ wrBudget C ((x.pairs.length : ℝ) * (x.D : ℝ) ^ γq) ∧
        (ThinQuery ε K).Correct x outs) :
    ∃ A' : WRAlgo, ∃ C' : ℝ, 0 < C' ∧
      ∀ (x : ThinInst ε K) (w : ℕ), WROK A'.wc x.enc w →
        ∃ out : List ℕ,
          RunsWithin A'.prog w x.enc
            (wrBudget C' ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γp
              + (x.pairs.length : ℝ) * (x.D : ℝ) ^ γq
              + (x.enc.length : ℝ) + (x.pairs.length : ℝ) + 1)) out ∧
          out = x.pairs.map (fun p => wrInt (x.prod p.1 p.2)) := by sorry

end OpenProblems.QEDM032
