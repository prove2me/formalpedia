-- Prove2me | Theorems.hex_f6.hex_b5.Thm_GlobalTheory_T_rationalUnitary_orthonormalCoords_isColumnIsometry
-- name    : GlobalTheory.T.rationalUnitary_orthonormalCoords_isColumnIsometry
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:18:08.449179+00:00
-- url     : https://prove2.me/theorems/f6b55dfd-eb20-5636-81ee-b56cbb5fed9c
-- title:
--   T: rational Unitary orthonormal Coords is Column Isometry
-- statement:
--   The T construction uses the rational Unitary orthonormal Coords is Column Isometry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RationalUnitaryOrthonormalCoordsIsColumnIsometryStatement.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RationalUnitaryOrthonormalCoordsIsColumnIsometryStatement.lean#L7-L10

import Mathlib
import Definitions.hex_53.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RationalUnitaryOrthonormalCoordsIsColumnIsometry
import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_f6.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RationalUnitaryOrthonormalCoordsIsColumnIsometryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rationalUnitary_orthonormalCoords_isColumnIsometry : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a =>
    ∀ i (hi : i ≤ D.R.m) (γ : GL (Fin (D.R.N i)) D.host.E), γ ∈ UJ (sigD D : D.host.E →+* D.host.E) (gramN D i hi) →
      ∃ g : UF t.X.E (D.R.N i), seamGL t.seam g.1 = A.crd i hi * γ * (A.crd i hi)⁻¹) := by sorry
