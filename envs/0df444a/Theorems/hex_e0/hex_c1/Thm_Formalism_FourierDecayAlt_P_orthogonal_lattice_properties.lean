-- Prove2me | Theorems.hex_e0.hex_c1.Thm_Formalism_FourierDecayAlt_P_orthogonal_lattice_properties
-- name    : Formalism.FourierDecayAlt.P.orthogonal_lattice_properties
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:01:40.695852+00:00
-- url     : https://prove2.me/theorems/e0c1f199-8c2f-496d-914d-44329749543e
-- title:
--   P: orthogonal lattice properties
-- statement:
--   The P construction uses the orthogonal lattice properties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntegralLatticeRefinementIdentity.lean#L435-L438
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntegralLatticeRefinementIdentity.lean#L435-L438

import Definitions.hex_ae.hex_a9.Def_Formalism_HermitianCurvature_ThetaExistenceInductiveFromPieces
import Definitions.hex_9d.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelNonzeroModulusDeterminantEq
import Definitions.hex_f7.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralLatticeRefinementIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.FourierDecayAlt.A5 Formalism.FourierDecayAlt.A6 Formalism.FourierDecayAlt.P.A5x5
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt.P.A6x3

theorem Formalism.FourierDecayAlt.P.orthogonal_lattice_properties : Formalism.FourierDecayAlt.A6.PerpLat := by sorry
