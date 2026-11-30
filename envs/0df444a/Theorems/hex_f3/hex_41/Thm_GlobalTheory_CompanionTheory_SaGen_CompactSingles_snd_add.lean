-- Prove2me | Theorems.hex_f3.hex_41.Thm_GlobalTheory_CompanionTheory_SaGen_CompactSingles_snd_add
-- name    : GlobalTheory.CompanionTheory.SaGen.CompactSingles.snd_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:12:46.139876+00:00
-- url     : https://prove2.me/theorems/f3413c16-b706-5da7-b410-0b6b221482c7
-- title:
--   Compact Singles: snd add
-- statement:
--   The Compact Singles construction uses the snd add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsCompactSpecialUnitarySupport.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsCompactSpecialUnitarySupport.lean#L34-L36

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_fc.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjMemSupp
import Definitions.hex_2c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxProduct
import Definitions.hex_47.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactSpecialUnitarySupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.CompactSingles
open GlobalTheory.CompanionTheory.StrongApproxSub GlobalTheory.CompanionTheory.Sa2Prod
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.SaGen.CompactSingles.snd_add (a b : AF F) (v : HeightOneSpectrum (𝓞 F)) :
    evalV F v (sndA F (a + b)) = evalV F v (sndA F a) + evalV F v (sndA F b) := by sorry
