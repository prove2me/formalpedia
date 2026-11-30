-- Prove2me | Theorems.hex_e3.hex_b7.Thm_GlobalTheory_CompanionTheory_RgEisFin_gFun_add
-- name    : GlobalTheory.CompanionTheory.RgEisFin.gFun_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:01:23.448845+00:00
-- url     : https://prove2.me/theorems/e3b7191b-ab97-5b57-8aab-709f4d513b8c
-- title:
--   Rg Eis Fin: g Fun add
-- statement:
--   The Rg Eis Fin construction uses the g Fun add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOfChiNeZero.lean#L194-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOfChiNeZero.lean#L194-L210

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_34.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOfChiNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisFin
open PositivityTheory.RgEis PositivityTheory.RgEis.TF GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup
variable {k : Type} [Field k] [NumberField k]

theorem GlobalTheory.CompanionTheory.RgEisFin.gFun_add {ι : Type} {ω : HeckeCharacter k} {M₀ M : ℕ} (hL : Lvl ω M₀ M) (i₀ : ι)
    (x h : ι → FiniteAdeleRing (𝓞 k) k) (hh : ∀ j, InM M (h j)) :
    gFun ω M i₀ (x + h) = gFun ω M i₀ x := by sorry
