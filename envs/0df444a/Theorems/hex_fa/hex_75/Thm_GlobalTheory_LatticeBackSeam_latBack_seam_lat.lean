-- Prove2me | Theorems.hex_fa.hex_75.Thm_GlobalTheory_LatticeBackSeam_latBack_seam_lat
-- name    : GlobalTheory.LatticeBackSeam.latBack_seam_lat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T21:06:19.810851+00:00
-- url     : https://prove2.me/theorems/fa75ebcb-acb8-5def-81bf-30185361d6a5
-- title:
--   Lattice Back Seam: lat Back seam lat
-- statement:
--   The Lattice Back Seam construction uses the lat Back seam lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LatBackSeamLat.lean#L8-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LatBackSeamLat.lean#L8-L37

import Mathlib
import Definitions.hex_d4.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemLatBack
import Definitions.hex_2b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatBackSeamLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.LatticeBackSeam

theorem GlobalTheory.LatticeBackSeam.latBack_seam_lat : ∀ {D : Formalism.BasicNotions.D7} {X : Formalism.L2.Col.Fields} (s : Formalism.L2.Ker.Seam D X) {n : ℕ}
    (N : Submodule (NumberField.RingOfIntegers (Formalism.L2.Col.Fields.E X)) (Formalism.L2.Col.Sp (Formalism.L2.Col.Fields.E X) n)),
    GlobalTheory.TwU.latBack s (Formalism.L2.Ker.Seam.lat s N) = N := by sorry
