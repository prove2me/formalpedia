-- Prove2me | Theorems.hex_fd.hex_71.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_scaleLattice_mul_81eca4443b1c
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_scaleLattice_mul_81eca4443b1c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:10:45.371632+00:00
-- url     : https://prove2.me/theorems/fd71ef3f-ba69-5032-bd00-030c491b77bc
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg scale Lattice mul 81eca4443b1c: P2 M Ground Theory Heights  Heights Chowla Selberg scale Lattice mul 81eca4443b1c
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg scale Lattice mul 81eca4443b1c construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg scale Lattice mul 81eca4443b1c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PMeanOverEmbeddings.lean#L31-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PMeanOverEmbeddings.lean#L31-L44

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_da.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_StatementsMean
import Definitions.hex_9b.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PPeriodLatticeCM
import Definitions.hex_51.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PMeanOverEmbeddings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField NumberField.InfinitePlace GroundTheory.Global GroundTheory.Global.Elliptic Module
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_scaleLattice_mul_81eca4443b1c (c : ℂ) (A B : Submodule ℤ ℂ) :
    scaleLattice c A * B = scaleLattice c (A * B) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«scaleLattice_mul» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_scaleLattice_mul_81eca4443b1c
