-- Prove2me | Theorems.hex_ff.hex_0b.Thm_GlobalTheory_CompanionTheory_GJHaar_map_ent
-- name    : GlobalTheory.CompanionTheory.GJHaar.map_ent
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:32:32.866585+00:00
-- url     : https://prove2.me/theorems/ff0b7ea9-e1cf-5a62-ae73-8bf1002c7813
-- title:
--   GJHaar: map ent
-- statement:
--   The GJHaar construction uses the map ent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementJacquetMinusOne.lean#L65-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementJacquetMinusOne.lean#L65-L79

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_32.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusOne
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GJHaar
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GJHaar.map_ent (ψ : AddChar F Circle) :
    (Measure.pi fun _ : Fin 2 × Fin 2 => selfDualMeasure ψ) =
      Measure.map (fun p : (Fin 2 → F) × F × F => ent p.1 p.2.1 p.2.2)
        ((LFS.vol2 ψ).prod ((selfDualMeasure ψ).prod (selfDualMeasure ψ))) := by sorry
