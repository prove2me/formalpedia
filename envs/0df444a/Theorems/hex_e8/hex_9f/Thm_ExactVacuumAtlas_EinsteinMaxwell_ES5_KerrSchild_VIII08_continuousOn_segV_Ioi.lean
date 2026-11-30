-- Prove2me | Theorems.hex_e8.hex_9f.Thm_ExactVacuumAtlas_EinsteinMaxwell_ES5_KerrSchild_VIII08_continuousOn_segV_Ioi
-- name    : ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild.VIII08.continuousOn_segV_Ioi
-- status  : Proved
-- author  : @He Wang
-- created : 2026-11-11T13:28:51.365864+00:00
-- url     : https://prove2.me/theorems/e89f12dc-0268-4bca-a4c7-1abf0cf4f287
-- title:
--   Supporting lemma: VIII08.continuousOn_segV_Ioi
-- statement:
--   If hg is continuous on [3,infinity), segV(hg) is continuous on (3,infinity).
--
--   Scope: This node asserts exactly its displayed Lean statement with every hypothesis retained. Its role in Atlas VIII does not narrow more general supporting results to the fixed RN anchor. The project does not establish a finite-rotation spacetime, extension of such a spacetime through a horizon, or a normalized physical magnetic moment. Radial endpoint extensions proved in the displayed theorems are retained. No literature priority is claimed.
-- source:
--   Project formalization, frozen source commit 323deba9a80475cfd477eb35bd415aa9d2dc18ff; Atlas/EinsteinMaxwell/ES5/KerrSchild/VIII08/Picard.lean, lines 143-157; SHA-256 d578155f694b71182849b0762856b4b8a2f33e946c95905a68a3a725bab836a6. No public repository URL is claimed. Background radial equations: Froeb et al., EPJC 82 (2022) 215, https://arxiv.org/abs/2112.13266 (background citation, not a claimed source of this exact formal theorem).

import Mathlib
import Definitions.hex_61.hex_f0.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_PaperGauge
import Definitions.hex_65.hex_63.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_VII18RationalClass
import Definitions.hex_25.hex_1d.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_VIII04_BVP
import Definitions.hex_a1.hex_8b.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_VIII04_Background
import Definitions.hex_57.hex_6d.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_VIII04_Linearize
import Definitions.hex_ab.hex_b9.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_VIII08_Ops
import Definitions.hex_a8.hex_44.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_VIII08_Picard
open Set Filter Topology MeasureTheory intervalIntegral
open scoped ContDiff Interval
open ExactVacuumAtlas
open ExactVacuumAtlas.EinsteinMaxwell
open ExactVacuumAtlas.EinsteinMaxwell.ES5
open ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild
open ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild.VIII08
set_option maxHeartbeats 2000000
open ExactVacuumAtlas ExactVacuumAtlas.EinsteinMaxwell ExactVacuumAtlas.EinsteinMaxwell.D
open ExactVacuumAtlas.EinsteinMaxwell.ES5
open ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild.Radial
open ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild.VIII04

theorem ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild.VIII08.continuousOn_segV_Ioi {hg : ℝ → ℝ} (hh : ContinuousOn hg (Ici 3)) :
    ContinuousOn (segV hg) (Ioi 3) := by sorry
