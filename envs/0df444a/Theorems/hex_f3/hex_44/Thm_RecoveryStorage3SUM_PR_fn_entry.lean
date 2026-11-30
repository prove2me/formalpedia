-- Prove2me | Theorems.hex_f3.hex_44.Thm_RecoveryStorage3SUM_PR_fn_entry
-- name    : RecoveryStorage3SUM.PR.fn_entry
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:21:28.276808+00:00
-- url     : https://prove2.me/theorems/f34453dd-90e3-54ee-9e38-93f29600c31e
-- title:
--   Every stored Fiat–Naor word fits the guest word width
-- statement:
--   This lemma supports the Fiat–Naor build step `fn_one` (Algorithm 1, line 8) and belongs to the verified word-RAM implementation of the preprocessing program (Algorithm 1) of the rational-$\varepsilon$ data structure for preprocessed 3SUM.
--
--   **Content.** Entry bound: every stored word lies in `[-1, 2^(wg-1))` for the guest width `wg = wordWidth bg N`, `bg ≥ D + 10`, when the coin values are below `P`.
--
--   It is used in the proof of `RecoveryStorage3SUM.PR.fn_one`, which builds one Fiat–Naor structure inside the host preprocessing program.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §3.1, Algorithm 1, p.7

import Mathlib
import Definitions.hex_06.hex_02.Def_RecoveryStorage3SUM_PR

set_option autoImplicit false

namespace RecoveryStorage3SUM.PR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RS3_RR

/-- **[FN, pure]** Entry bound: every stored word lies in `[-1, 2^(wg-1))` for the guest width
`wg = wordWidth bg N`, `bg ≥ D + 10`, when the coin values are below `P`. -/
theorem fn_entry (N T D bg : ℕ) (f : ℕ → ℕ) (dr : ℕ → ℕ) (hN : 1 ≤ N) (hT : 1 ≤ T)
    (hTN : T ≤ N) (hf : IsSelfMap N f) (hD : 1 ≤ D) (hbg : D + 10 ≤ bg)
    (hdr : ∀ i, dr i < (params N T D f).P) :
    ∀ a < (storedList N T D f dr).length, -1 ≤ (storedList N T D f dr).getD a 0 ∧
      (storedList N T D f dr).getD a 0 < 2 ^ (wordWidth bg N - 1) := by sorry

end RecoveryStorage3SUM.PR
