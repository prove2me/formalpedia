-- Prove2me | Theorems.hex_e2.hex_1f.Thm_StabExtentRank_lemma_4_2
-- name    : StabExtentRank.lemma_4_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:22.169393+00:00
-- url     : https://prove2.me/theorems/e21f887e-d872-55c7-bfa1-9fd7baf40633
-- title:
--   Lemma 4.2 — decomposition into maximally entangled stabilizer states
-- statement:
--   Every normalized stabilizer state $|s\rangle$ on $2n$ qubits, with entanglement deficit $a(|s\rangle)$ across the balanced cut, satisfies
--   $$\Lambda_M(|s\rangle)\le2^{a(|s\rangle)/2}.\tag{4.5}$$
--
--   Low deficit thus means cheap decomposition into Clifford Choi states.
--
--   Differences from the source: none.
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Lemma 4.2, p. 15

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_28.hex_73.Def_StabExtentRank_Basic
import Definitions.hex_97.hex_90.Def_StabExtentRank_Choi

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/-- Lemma 4.2 (Decomposition into maximally entangled stabilizer states; arXiv:2610.06819v1,
p. 15). Every normalized stabilizer state `s` on `2n` qubits satisfies `Λ_M(s) ≤ 2^{a(s)/2}`
(eq. (4.5)). -/
theorem lemma_4_2 {n : ℕ} (s : QState (n + n)) (hs : IsStabilizerState s) :
    lamM s ≤ (2 : ℝ) ^ (deficit s / 2) := by sorry

end StabExtentRank
