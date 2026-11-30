-- Prove2me | Theorems.hex_dd.hex_ff.Thm_GlobalTheory_CompanionTheory_SatakeBound_LargeLattice_mem_of_div_sub_one
-- name    : GlobalTheory.CompanionTheory.SatakeBound.LargeLattice.mem_of_div_sub_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:53:30.914586+00:00
-- url     : https://prove2.me/theorems/ddffa472-7422-4e35-af9e-78344e42c1f5
-- title:
--   Large Lattice: mem of div sub one
-- statement:
--   The Large Lattice construction uses the mem of div sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationLtOneOfDiv.lean#L118-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationLtOneOfDiv.lean#L118-L125

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_1a.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfDiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBound GlobalTheory.CompanionTheory.SatakeBound.LargeLattice
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.SatakeBound.LargeLattice.mem_of_div_sub_one {ι : Type} [DecidableEq ι] {c : ℕ} {A : Matrix ι ι F}
    (h : Div c (A - 1)) (i j : ι) : A i j ∈ 𝒪[F] := by sorry
