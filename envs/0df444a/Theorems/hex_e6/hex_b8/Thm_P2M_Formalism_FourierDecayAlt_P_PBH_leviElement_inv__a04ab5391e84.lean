-- Prove2me | Theorems.hex_e6.hex_b8.Thm_P2M_Formalism_FourierDecayAlt_P_PBH_leviElement_inv__a04ab5391e84
-- name    : P2M_Formalism_FourierDecayAlt_P_PBH_leviElement_inv__a04ab5391e84
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:13:35.593276+00:00
-- url     : https://prove2.me/theorems/e6b85329-875c-5ef4-8479-d0bdff71d5c0
-- title:
--   P2 M Formalism Fourier Decay Alt P PBH levi Element inv  a04ab5391e84: P2 M Formalism Fourier Decay Alt P PBH levi Element inv  a04ab5391e84
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBH levi Element inv  a04ab5391e84 construction uses the P2 M Formalism Fourier Decay Alt P PBH levi Element inv  a04ab5391e84 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalUnipotentFirstBasisEqOne.lean#L588-L590
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalUnipotentFirstBasisEqOne.lean#L588-L590

import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_ec.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PointStep
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
variable {k j ρ : ℕ}
open Dx2.Split

theorem P2M_Formalism_FourierDecayAlt_P_PBH_leviElement_inv__a04ab5391e84 {n : ℕ} (q : Matrix (Fin n) (Fin n) ℂ) (hq : IsUnit q.det) : (U.muP k n ρ q)⁻¹ = U.muP k n ρ q⁻¹ := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBH».«leviElement_inv'» := P2M_Formalism_FourierDecayAlt_P_PBH_leviElement_inv__a04ab5391e84
