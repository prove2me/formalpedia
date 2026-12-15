-- Prove2me | Theorems.hex_ef.hex_ac.Thm_DensityBasics_isDensityMatrix_conj
-- name    : DensityBasics.isDensityMatrix_conj
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T04:43:59.916835+00:00
-- url     : https://prove2.me/theorems/efac6e33-7287-54f1-8c83-6daab8d4d129
-- title:
--   Isometric conjugation preserves density matrices
-- statement:
--   **Unitary conjugation preserves states.** If $U$ is an isometry, $U^{\dagger}U = I$, and $\rho$ is a
--   density matrix — positive semidefinite with unit trace — then so is $U \rho U^{\dagger}$:
--
--   $$U^{\dagger}U = I,\ \rho \succeq 0,\ \operatorname{tr}\rho = 1 \;\implies\; U\rho U^{\dagger} \succeq 0,\ \operatorname{tr}(U\rho U^{\dagger}) = 1 .$$
--
--   This is the basic well-definedness fact behind every change of basis and every unitary evolution of
--   a mixed state: positivity is preserved because $U \rho U^{\dagger}$ is a congruence of a positive
--   operator, and the trace is preserved by cyclicity.
--
--   **Formalization Note** `QAlgorithms.IsDensityMatrix` is positive semidefiniteness together with
--   trace one. The hypothesis is stated as the isometry identity `Uᴴ * U = 1` rather than membership in
--   a unitary group, so that it applies verbatim to any matrix shown to satisfy it.
-- source:
--   Derived statement, proved here. The well-definedness fact behind every change of basis and unitary evolution of a mixed state: an isometric congruence of a density matrix is a density matrix. Nannicini p.35, Def. 1.55 (density matrices); de Wolf p.140.

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information

open QAlgorithms

open scoped Matrix ComplexOrder

namespace DensityBasics

theorem isDensityMatrix_conj {ι : Type*} [Fintype ι] [DecidableEq ι] {U ρ : Matrix ι ι ℂ}
    (hU : Uᴴ * U = 1) (hρ : IsDensityMatrix ρ) : IsDensityMatrix (U * ρ * Uᴴ) := by sorry

end DensityBasics
