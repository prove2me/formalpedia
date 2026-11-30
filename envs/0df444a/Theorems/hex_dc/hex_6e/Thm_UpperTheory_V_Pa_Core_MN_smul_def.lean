-- Prove2me | Theorems.hex_dc.hex_6e.Thm_UpperTheory_V_Pa_Core_MN_smul_def
-- name    : UpperTheory.V.Pa.Core.MN.smul_def
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:12:05.31444+00:00
-- url     : https://prove2.me/theorems/dc6e68dd-b79c-5d05-9dcf-94a5b60604d7
-- title:
--   MN: smul def
-- statement:
--   The MN construction uses the smul def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/AnnihilatorBaseChange/SpecializationMapCompUniversalSection.lean#L130-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/AnnihilatorBaseChange/SpecializationMapCompUniversalSection.lean#L130-L130

import Definitions.hex_60.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchedSupportCompletions
import Definitions.hex_f3.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_UltraDefs
import Definitions.hex_0a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsWeaklyRegularIffIsQuasiRegularSeqOfIsLocalRing
import Definitions.hex_cc.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_SpecializationMapCompUniversalSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Pa UpperTheory.V.Pa.Core
attribute [instance] PMod.ring PMod.alg PMod.add PMod.mod
variable {l : ℕ} [Fact l.Prime] {L : Loc} {G0 : Glob l L} {T : TWGrp G0} (Λ : Lim T)
variable {n : ℕ} {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O] {r : Resid G0.frame O n}
  {B : Type} [CommRing B] [Algebra O B] [IsCO O B] {u : Pair r B} {J : Ideal B} {D : ℕ} (A : TWAut u J Unit D T)
attribute [instance] RRObj.ring RRObj.alg RRObj.co
variable {Λ A} (W : RRObj Λ A)
variable {W} (m : RMaps W)

theorem UpperTheory.V.Pa.Core.MN.smul_def (N : ℕ) (a : W.R) (x : MN m N) : a • x = m.ρ N a • x := by sorry
