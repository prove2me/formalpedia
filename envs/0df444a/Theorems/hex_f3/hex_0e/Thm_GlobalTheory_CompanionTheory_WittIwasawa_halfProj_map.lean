-- Prove2me | Theorems.hex_f3.hex_0e.Thm_GlobalTheory_CompanionTheory_WittIwasawa_halfProj_map
-- name    : GlobalTheory.CompanionTheory.WittIwasawa.halfProj_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:19:44.474762+00:00
-- url     : https://prove2.me/theorems/f30e1147-1587-52d1-9e92-90cd1f796435
-- title:
--   Witt Iwasawa: half Proj map
-- statement:
--   The Witt Iwasawa construction uses the half Proj map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitaryCommuting.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitaryCommuting.lean#L26-L30

import Mathlib
import Definitions.hex_b5.hex_da.Def_GroundTheory_AutomorphicForms_RealGroupsIwasawa
import Definitions.hex_08.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyPfLoc
import Definitions.hex_68.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitaryCommuting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WittIwasawa
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem GlobalTheory.CompanionTheory.WittIwasawa.halfProj_map {T : V →ₗ[ℂ] V} (hT2 : ∀ x, T (T x) = x) {s : ℂ} (hs2 : s * s = 1) (x : V) :
    halfProj T s (T x) = s • halfProj T s x := by sorry
