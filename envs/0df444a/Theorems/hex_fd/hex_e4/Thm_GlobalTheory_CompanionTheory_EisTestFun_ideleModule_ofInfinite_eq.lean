-- Prove2me | Theorems.hex_fd.hex_e4.Thm_GlobalTheory_CompanionTheory_EisTestFun_ideleModule_ofInfinite_eq
-- name    : GlobalTheory.CompanionTheory.EisTestFun.ideleModule_ofInfinite_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:01:41.328675+00:00
-- url     : https://prove2.me/theorems/fde4d8d4-d4c2-5c1a-bb93-64577df694ca
-- title:
--   Eis Test Fun: idele Module of Infinite eq
-- statement:
--   The Eis Test Fun construction uses the idele Module of Infinite eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousInfiniteIdeleInclusion.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousInfiniteIdeleInclusion.lean#L22-L31

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_ad.hex_08.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaInfinite
import Definitions.hex_61.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousInfiniteIdeleInclusion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisTestFun
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup PositivityTheory.RgEis PositivityTheory.RgEis.TF
variable {k : Type} [Field k] [NumberField k]

theorem GlobalTheory.CompanionTheory.EisTestFun.ideleModule_ofInfinite_eq (a : (InfiniteAdeleRing k)ˣ) :
    (ideleModule k (ofInfinite a) : ℝ) = ∏ w : InfinitePlace k, ‖(a : InfiniteAdeleRing k) w‖ ^ w.mult := by sorry
