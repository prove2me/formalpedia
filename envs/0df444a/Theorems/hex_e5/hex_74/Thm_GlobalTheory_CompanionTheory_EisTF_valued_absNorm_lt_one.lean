-- Prove2me | Theorems.hex_e5.hex_74.Thm_GlobalTheory_CompanionTheory_EisTF_valued_absNorm_lt_one
-- name    : GlobalTheory.CompanionTheory.EisTF.valued_absNorm_lt_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:01:39.112278+00:00
-- url     : https://prove2.me/theorems/e574e18a-22cd-5884-a349-961fb5fa5bf0
-- title:
--   Eis TF: valued abs Norm lt one
-- statement:
--   The Eis TF construction uses the valued abs Norm lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NatCastFiniteAdeleApply.lean#L28-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NatCastFiniteAdeleApply.lean#L28-L38

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_6d.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatCastFiniteAdeleApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.Global.IdeleGroup PositivityTheory.RgEis PositivityTheory.RgEis.TF
open WithZero Multiplicative
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisTF
variable {k : Type} [Field k] [NumberField k]

theorem GlobalTheory.CompanionTheory.EisTF.valued_absNorm_lt_one (v : HeightOneSpectrum (𝓞 k)) :
    Valued.v ((Ideal.absNorm v.asIdeal : ℕ) : v.adicCompletion k) < 1 := by sorry
