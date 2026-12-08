-- Prove2me | Theorems.hex_dd.hex_1a.Thm_BrickworkShadows_eq_48_lc_frame_operator
-- name    : BrickworkShadows.eq_48_lc_frame_operator
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:50:56.625619+00:00
-- url     : https://prove2.me/theorems/dd1af92f-b3e9-5c1f-8a50-7f2b8bb17374
-- title:
--   Eq. (48) — local Clifford frame operator: $(u|S_{LC}|v)=\delta_{u,v}\,3^{-|\mathrm{supp}_{LC}(v)|}$
-- statement:
--   For local Clifford shadows on $N\ge1$ qubits ($U=U_1\otimes\cdots\otimes U_N$, independent uniformly random single-qubit Clifford unitaries modulo phase), the frame operator is diagonal in the Pauli basis and $(v|S_{LC}|v)=1/3^{|\mathrm{supp}_{LC}(v)|}$.
--
--   Differences from the source:
--   - encoding: uniform single-qubit Clifford unitaries (modulo phase) → uniform average (Nat.card⁻¹ · finsum) over tuples of single-qubit Clifford classes modulo global phase, frame element pauliElemE; reason: Lean convention for a uniform average over a finite group; same distribution
-- source:
--   arXiv:2211.09835v2, App. A.1, Eq. (48), p. 17

import Mathlib
import Definitions.hex_4d.hex_3e.Def_BrickworkShadows_Clifford

namespace BrickworkShadows

/-- arXiv:2211.09835v2, App. A.1, Eq. (48), p. 17 (with Eq. (47)): for local Clifford shadows on
`N ≥ 1` qubits (independent uniformly random single-qubit Clifford unitaries modulo phase), the
frame operator is diagonal in the Pauli basis and `(v|S_LC|v) = 1/3^{|supp_LC(v)|}`. -/
theorem eq_48_lc_frame_operator (N : ℕ) (hN : 1 ≤ N) (u v : PauliLabel N) :
    lcFrameElem N u v = if u = v then (((1 / 3 : ℝ) ^ (suppLC v).card : ℝ) : ℂ) else 0 := by sorry

end BrickworkShadows
