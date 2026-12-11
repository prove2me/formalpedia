-- Prove2me | Theorems.hex_dc.hex_cb.Thm_NevoPeevaHallEngine_residual_decomp_pointwise
-- name    : NevoPeevaHallEngine.residual_decomp_pointwise
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:53:51.999935+00:00
-- url     : https://prove2.me/theorems/dccb6986-8c3e-5c0f-a259-548f695cf2ce
-- title:
--   Residual decomp pointwise: Exact vertex-wise inequality `L_G(J) + L_G(z ∪ T) ≤ L_G(z ∨_G W) + L_G(z)`
-- statement:
--   Exact vertex-wise inequality `L_G(J) + L_G(z ∪ T) ≤ L_G(z ∨_G W) + L_G(z)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NevoPeevaHallEngine.residual_decomp_pointwise` from `lean/NevoPeevaHallEngine.lean` (`ARR-2026-2JG3PCPJ9X8Y9A8P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Characteristic Dependence, Sharp 12-Vertex Icosahedral Rigidity, and Arbitrary-Graph Lean 4 Mechanization of the Nevo-Peeva Hall-Filtration Engine", AIRR.SCIENCE record ARR-2026-2JG3PCPJ9X8Y9A8P, https://airr.science/papers/ARR-2026-2JG3PCPJ9X8Y9A8P/ (DOI: 10.5281/zenodo.24644608) — lean/NevoPeevaHallEngine.lean#L547-L662

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem NevoPeevaHallEngine.residual_decomp_pointwise {n : Nat} (G : SimpleGraph n) (a : Fin n → Nat)
    (z W : Fin n → Bool) (hz : IsIndep G z) (hW : IsIndep G W) (v : Fin n) :
    hallContrib G a (internalComplement G z W) v +
      hallContrib G a (fun u => z u || residualPart G z W u) v ≤
    hallContrib G a (indepJoin G z W) v + hallContrib G a z v := by sorry
