-- Prove2me | Theorems.hex_ed.hex_cf.Thm_P2M_GlobalTheory_CompanionTheory_TiArch_ti_mul__99c65803fc7a
-- name    : P2M_GlobalTheory_CompanionTheory_TiArch_ti_mul__99c65803fc7a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:13:43.575541+00:00
-- url     : https://prove2.me/theorems/edcf80db-1736-5d28-9652-d48077730f50
-- title:
--   P2 M Global Theory Companion Theory Ti Arch ti mul  99c65803fc7a: P2 M Global Theory Companion Theory Ti Arch ti mul  99c65803fc7a
-- statement:
--   The P2 M Global Theory Companion Theory Ti Arch ti mul  99c65803fc7a construction uses the P2 M Global Theory Companion Theory Ti Arch ti mul  99c65803fc7a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchSmoothCompTransposeInv.lean#L120-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchSmoothCompTransposeInv.lean#L120-L124

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_65.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchSmoothCompTransposeInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TiArch
open scoped ContDiff
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_TiArch_ti_mul__99c65803fc7a {R : Type*} [CommRing R] {m : Type*} [Fintype m] [DecidableEq m] (a b : GL m R) :
    ti (a * b) = ti a * ti b := by sorry

alias «GlobalTheory».«CompanionTheory».«TiArch».«ti_mul'» := P2M_GlobalTheory_CompanionTheory_TiArch_ti_mul__99c65803fc7a
