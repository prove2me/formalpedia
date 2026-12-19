-- Prove2me | Theorems.hex_de.hex_9d.Thm_CVQKD_Invariant_regroupedPassive_polynomial
-- name    : CVQKD.Invariant.regroupedPassive_polynomial
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:19:51.514457+00:00
-- url     : https://prove2.me/theorems/de9d5f30-865d-5c75-a2bd-17767fe7ea84
-- title:
--   regrouped Passive polynomial (Invariant.ModeRegrouping)
-- statement:
--   In the `CVQKD.Invariant.ModeRegrouping` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Invariant.regroupedPassive_polynomial`) establishes the following result: The explicitly regrouped action has precisely W_U and its conjugate-copy one-particle substitution on every finite polynomial, including non-pair states.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 8 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Invariant.regroupedPassive_polynomial` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Invariant.regroupedPassive_polynomial (n : ℕ) (U : ModeUnitary n) (p : MvPolynomial (PhysicalModes n) ℂ) : modeRename (regroupABCopy n) (passiveAction n U (polynomialVector p)) = polynomialVector (linearSubstitution (Matrix.fromBlocks (abMatrix n U) 0 0 ((abMatrix n U).map (starRingEnd ℂ))) (rename (regroupABCopy n) p))`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Invariant/ModeRegrouping.lean#L59-L68

import Definitions.hex_45.hex_90.Def_CVQKD_Fock_CopyTensor
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_76.hex_de.Def_CVQKD_Fock_Gram
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_ff.hex_92.Def_CVQKD_Invariant_ModeRegrouping
import Definitions.hex_63.hex_ab.Def_CVQKD_Invariant_PhotonSectors
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical
open CVQKD
open CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial Matrix
variable {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]

theorem CVQKD.Invariant.regroupedPassive_polynomial (n : ℕ) (U : ModeUnitary n)
    (p : MvPolynomial (PhysicalModes n) ℂ) :
    modeRename (regroupABCopy n) (passiveAction n U (polynomialVector p)) =
      polynomialVector (linearSubstitution
        (Matrix.fromBlocks (abMatrix n U) 0 0 ((abMatrix n U).map (starRingEnd ℂ)))
        (rename (regroupABCopy n) p)) := by sorry
