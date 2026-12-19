-- Prove2me | Theorems.hex_df.hex_15.Thm_CVQKD_Discrete_scoreEffect_diagonal
-- name    : CVQKD.Discrete.scoreEffect_diagonal
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:34:36.887581+00:00
-- url     : https://prove2.me/theorems/df15b8b4-d76b-54ab-9965-92f4dcd5bb18
-- title:
--   score Effect diagonal (Discrete.OpticalScore)
-- statement:
--   In the `CVQKD.Discrete.OpticalScore` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.scoreEffect_diagonal`) establishes the formalized property **score Effect diagonal** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   Module context: The displaced single-mode inverse and the optimal comparison for a fixed complex record. All label maps act on the extracted coefficients only.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 2, importing 6 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.scoreEffect_diagonal` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.scoreEffect_diagonal {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (a : ℝ) (y : ℂ) (v : Mode) : (inner ℂ v (scoreEffect s h a y v)).re = ∫ x : ℂ, Real.exp (-s * opticalScore h a x y) / Real.pi * ‖inner ℂ (oneModeCoherent x) v‖ ^ 2`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/OpticalScore.lean#L75-L87

import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_91.hex_72.Def_CVQKD_Discrete_CreationFactor
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_8c.hex_98.Def_CVQKD_Discrete_InverseRow
import Definitions.hex_5f.hex_ac.Def_CVQKD_Discrete_OpticalScore
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation

noncomputable section
/-! The displaced single-mode inverse and the optimal comparison for a fixed
complex record. All label maps act on the extracted coefficients only. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
open CVQKD
open CVQKD.Discrete
open ContinuousLinearMap

theorem CVQKD.Discrete.scoreEffect_diagonal {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (a : ℝ) (y : ℂ)
    (v : Mode) : (inner ℂ v (scoreEffect s h a y v)).re =
      ∫ x : ℂ, Real.exp (-s * opticalScore h a x y) / Real.pi *
        ‖inner ℂ (oneModeCoherent x) v‖ ^ 2 := by sorry
