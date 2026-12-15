-- Prove2me | Theorems.hex_e1.hex_ef.Thm_CollectivityEntanglement_lemma_15
-- name    : CollectivityEntanglement.lemma_15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:09:57.174555+00:00
-- url     : https://prove2.me/theorems/e1efd269-6a18-5d06-a0ad-016f4202043e
-- title:
--   Lemma 15 — X ≤ 2⟨0|X|0⟩1 + 2‖X‖Q for X ≥ 0
-- statement:
--   For X ≥ 0, a normalized vector |0⟩ and Q = 1 − |0⟩⟨0|: X ≤ 2⟨0|X|0⟩1 + 2‖X‖Q.
--
--   Differences from the source:
--   - encoding: operator inequality X ≤ Y → Y − X positive semidefinite; reason: same content
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Lemma 15, p. 61 (PDF 76)

import Mathlib
import Definitions.hex_be.hex_23.Def_CollectivityEntanglement_Basic

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace CollectivityEntanglement

open Classical

/-- Lemma 15 (Supplementary p. 61, PDF 76). For `X ≥ 0`, a normalized vector `|0⟩` and
`Q = 1 − |0⟩⟨0|`: `X ≤ 2⟨0|X|0⟩ 1 + 2‖X‖ Q` (Loewner order). -/
theorem lemma_15 {κ : Type*} [Fintype κ] [DecidableEq κ] (X : Matrix κ κ ℂ) (hX : X.PosSemidef)
    (e : κ → ℂ) (he : vnorm e = 1) :
    ((2 * (expect X e).re : ℝ) • (1 : Matrix κ κ ℂ) + ((2 * opNorm X : ℝ) : ℂ) • (1 - ketbra e e) -
      X).PosSemidef := by sorry

end CollectivityEntanglement
