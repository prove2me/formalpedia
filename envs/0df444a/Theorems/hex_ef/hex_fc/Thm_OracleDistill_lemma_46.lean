-- Prove2me | Theorems.hex_ef.hex_fc.Thm_OracleDistill_lemma_46
-- name    : OracleDistill.lemma_46
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:56:33.080499+00:00
-- url     : https://prove2.me/theorems/effc0796-807f-59d2-97ea-5a0b9b5341f0
-- title:
--   Lemma 46 — noisy Simon sampling = LSN samples with τ = (1 − (1−4p/3)^{|s|})/2
-- statement:
--   (Noisy Simon sampling reproduces the LSN problem; arXiv:2609.31596v1, Lemma 46, p. 95). Simon's algorithm, run with the i.i.d.-depolarizing Simon oracle `Õ_f = D_p^{⊗2n} ∘ O_f` for an `f` satisfying the promise of Simon's problem with hidden string `s`, samples bitstrings distributed exactly as in the LSN problem with parameters `n` and `τ = (1/2)(1 − (1 − 4p/3)^{|s|})`: `Pr[y] = (2/N)(1 − τ)` if `y·s = 0 mod 2`, `(2/N)τ` if `y·s = 1 mod 2` (G10), and bitstrings measured in different rounds are independent. Formalized: for every number `k` of rounds (each a fresh `|0^n⟩|+⟩^{⊗n}`, `H^{⊗n}`, one query, `H^{⊗n}`, measurement of the index register), the joint law of the outcomes is the product of the LSN law; phase-oracle convention; `s ≠ 0`, `p ∈ [0, 1]`.
--
--   Differences from the source:
--   - encoding: samples distributed as LSN; bitstrings of different rounds independent → for every k, the joint law of the k measured strings (k fresh rounds, each with its own noisy query) is ∏ LSN(y_i); phase-oracle convention; s ≠ 0, p ∈ [0,1]; reason: independence as a product law; one round is k = 1
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 46, p. 95

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2
import Definitions.hex_91.hex_3e.Def_OracleDistill_QueryProblems

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 46** (Noisy Simon sampling reproduces the LSN problem; arXiv:2609.31596v1, Lemma 46,
p. 95). Simon's algorithm, run with the i.i.d.-depolarizing Simon oracle `Õ_f = D_p^{⊗2n} ∘ O_f` for
an `f` satisfying the promise of Simon's problem with hidden string `s`, samples bitstrings
distributed exactly as in the LSN problem with parameters `n` and
`τ = (1/2)(1 − (1 − 4p/3)^{|s|})`: `Pr[y] = (2/N)(1 − τ)` if `y·s = 0 mod 2`, `(2/N)τ` if
`y·s = 1 mod 2` (G10), and bitstrings measured in different rounds are independent.
Formalized: for every number `k` of rounds (each a fresh `|0^n⟩|+⟩^{⊗n}`, `H^{⊗n}`, one query,
`H^{⊗n}`, measurement of the index register), the joint law of the outcomes is the product of the
LSN law; phase-oracle convention; `s ≠ 0`, `p ∈ [0, 1]`. -/
theorem lemma_46 (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : Bits n) (hs : s ≠ zeroB n)
    (f : Bits n → Bits n) (hf : f ∈ simonSet n s) (k : ℕ) (ys : Fin k → Bits n) :
    simonJointProb (iidDepolOracle p f) k ys =
      ∏ i, lsnProb s ((1 - (1 - 4 * p / 3) ^ weight s) / 2) (ys i) := by sorry

end OracleDistill
