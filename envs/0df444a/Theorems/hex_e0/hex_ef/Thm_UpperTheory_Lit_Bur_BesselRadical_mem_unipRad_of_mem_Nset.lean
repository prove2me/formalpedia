-- Prove2me | Theorems.hex_e0.hex_ef.Thm_UpperTheory_Lit_Bur_BesselRadical_mem_unipRad_of_mem_Nset
-- name    : UpperTheory.Lit.Bur.BesselRadical.mem_unipRad_of_mem_Nset
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:17:35.286937+00:00
-- url     : https://prove2.me/theorems/e0ef1f94-baa9-5601-96a9-b8af98ac8744
-- title:
--   Bessel Radical: mem unip Rad of mem Nset
-- statement:
--   The Bessel Radical construction uses the mem unip Rad of mem Nset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/MemBesselUnipotentRadicalOfMemCoordGroup.lean#L8-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/MemBesselUnipotentRadicalOfMemCoordGroup.lean#L8-L90

import Mathlib
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
import Definitions.hex_02.hex_bc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_MemBesselUnipotentRadicalOfMemCoordGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.BesselRadical

theorem UpperTheory.Lit.Bur.BesselRadical.mem_unipRad_of_mem_Nset {k r : ℕ} {u : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hu : u ∈ Formalism.QuantumDeterminants.Nset k r) : u ∈ unipRad (Formalism.QuantumDeterminants.Hpk k r) (colE k r) := by sorry
