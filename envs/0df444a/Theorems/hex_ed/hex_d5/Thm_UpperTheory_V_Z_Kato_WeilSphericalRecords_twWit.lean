-- Prove2me | Theorems.hex_ed.hex_d5.Thm_UpperTheory_V_Z_Kato_WeilSphericalRecords_twWit
-- name    : UpperTheory.V.Z.Kato.WeilSphericalRecords.twWit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T02:37:42.669317+00:00
-- url     : https://prove2.me/theorems/edd5524e-1b2d-5b50-9cdf-e48ea92401ba
-- title:
--   Weil Spherical Records: tw Wit
-- statement:
--   The Weil Spherical Records construction uses the tw Wit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/SphericalDecomposition/IrrOfTw.lean#L42-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/SphericalDecomposition/IrrOfTw.lean#L42-L54

import Definitions.hex_1d.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SphericalDecomposition_SphOfWit
import Definitions.hex_d4.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_AlgCyc
import Definitions.hex_4f.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SphericalDecomposition_IrrOfTw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp
open UpperTheory.V UpperTheory.V.Af UpperTheory.V.Z.Win UpperTheory.V.Z.Kato UpperTheory.V.Z.Kato.WeilSphericalRecords UpperTheory.Zero.LLC
open UpperTheory.V.Z.Kato.WeilSphericalRecords.TwistWitness

theorem UpperTheory.V.Z.Kato.WeilSphericalRecords.twWit :
    Af.Hypotheses₂ → AIsoTw → TwWit := by sorry
