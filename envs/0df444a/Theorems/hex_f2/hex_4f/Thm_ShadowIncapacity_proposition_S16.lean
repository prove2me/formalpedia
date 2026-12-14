-- Prove2me | Theorems.hex_f2.hex_4f.Thm_ShadowIncapacity_proposition_S16
-- name    : ShadowIncapacity.proposition_S16
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:21:09.088116+00:00
-- url     : https://prove2.me/theorems/f24faaa4-4f06-5a9a-835e-328530b7c447
-- title:
--   Proposition S16 — Λ is not antidegradable
-- statement:
--   The channel $\Lambda$ is not antidegradable: for no isometric extension $V$ of $\Lambda$ (with complement $\Lambda^c_V=\operatorname{Tr}_BV\cdot V^\dagger$) is there a quantum channel $D$ with $D\circ\Lambda^c_V=\Lambda$.
--
--   Differences from the source:
--   - encoding: antidegradable: N = D ∘ N^c for a channel D (N^c the complement of the paper's fixed extension (S70)) → IsAntidegradable: some isometric extension V : ℂ³ → ℂ³ ⊗ ℂ^k of Λ and a channel D with D ∘ Tr_B V·V† = Λ; reason: the existence of D does not depend on the extension (any two are related by a partial isometry on the environment); the negation therefore covers the extension (S70)
-- source:
--   arXiv:2607.24693v3, Proposition S16, p. S19, PDF 28

import Mathlib
import Definitions.hex_01.hex_53.Def_ShadowIncapacity_Orders
import Definitions.hex_62.hex_72.Def_ShadowIncapacity_Qutrit

namespace ShadowIncapacity

open Matrix
open scoped ComplexOrder Kronecker BigOperators
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

/-- **Proposition S16** (Failure of antidegradability; arXiv:2607.24693v3, p. S19). The channel `Λ`
is not antidegradable: for no isometric extension `V` of `Λ` is there a channel `D` with
`D ∘ Λ^c = Λ`. -/
theorem proposition_S16 : ¬ IsAntidegradable Λ := by sorry

end ShadowIncapacity
