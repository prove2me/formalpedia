-- Prove2me | Theorems.hex_f8.hex_3d.Thm_CVQKD_Heterodyne_integral_recorded_opticalAmplitude_norm_sq
-- name    : CVQKD.Heterodyne.integral_recorded_opticalAmplitude_norm_sq
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:23:02.222228+00:00
-- url     : https://prove2.me/theorems/f83dd584-7f0f-5de9-bcf5-0e5fdbd9d844
-- title:
--   integral recorded optical Amplitude norm sq (Heterodyne.RecordedMeasure)
-- statement:
--   In the `CVQKD.Heterodyne.RecordedMeasure` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Heterodyne.integral_recorded_opticalAmplitude_norm_sq`) establishes the following result: Full-Fock scalar Parseval with both continuous honest records retained.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 6 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Heterodyne.integral_recorded_opticalAmplitude_norm_sq` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Heterodyne.integral_recorded_opticalAmplitude_norm_sq (n : ℕ) (v : Space (ABModes n)) : (∫ z : Outcome n × Outcome n, ‖opticalAmplitude v (recordAmplitude n z.1 z.2)‖ ^ 2 ∂volume.prod volume) = Real.pi ^ (2 * n) * ‖v‖ ^ 2`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Heterodyne/RecordedMeasure.lean#L70-L78

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_59.hex_f9.Def_CVQKD_Heterodyne_RecordedMeasure
import Definitions.hex_4b.hex_d4.Def_CVQKD_Heterodyne_Resolution
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-!
# Ordinary volume for the two honest optical records

The displayed records are `(x,y)`, while the optical amplitude is `(x,conj y)`.
This change of variables is an actual real Hilbert isometry after replacing
the product norm by its `L²` norm. Its Jacobian is therefore exactly one.
-/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
open MeasureTheory
open CVQKD
open CVQKD.Heterodyne
open CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry

theorem CVQKD.Heterodyne.integral_recorded_opticalAmplitude_norm_sq (n : ℕ) (v : Space (ABModes n)) :
    (∫ z : Outcome n × Outcome n,
      ‖opticalAmplitude v (recordAmplitude n z.1 z.2)‖ ^ 2 ∂volume.prod volume) =
        Real.pi ^ (2 * n) * ‖v‖ ^ 2 := by sorry
