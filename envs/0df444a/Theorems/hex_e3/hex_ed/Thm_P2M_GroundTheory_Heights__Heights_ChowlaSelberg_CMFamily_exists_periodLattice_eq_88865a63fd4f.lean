-- Prove2me | Theorems.hex_e3.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_CMFamily_exists_periodLattice_eq_88865a63fd4f
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_CMFamily_exists_periodLattice_eq_88865a63fd4f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:04:04.15026+00:00
-- url     : https://prove2.me/theorems/e3edbd7a-7da8-5f24-8073-71a7a148c74d
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg CMFamily exists period Lattice eq 88865a63fd4f: P2 M Ground Theory Heights  Heights Chowla Selberg CMFamily exists period Lattice eq 88865a63fd4f
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg CMFamily exists period Lattice eq 88865a63fd4f construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg CMFamily exists period Lattice eq 88865a63fd4f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PeriodLatticeIdeal.lean#L147-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PeriodLatticeIdeal.lean#L147-L169

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_38.hex_91.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityHom
import Definitions.hex_df.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PeriodLatticeIdeal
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
open NumberField Module GroundTheory.Global GroundTheory.Global.Elliptic GroundTheory.Arith.Abelian WeierstrassCurve
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_CMFamily_exists_periodLattice_eq_88865a63fd4f (S : PrimeDiscriminant K) (F : CMFamily K)
    (s : F.k →+* ℂ) :
    ∃ (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (c : ℂ), c ≠ 0 ∧
      (F.periodLattice s : Set ℂ) = (c * ·) '' idealLattice (F.restrict s) I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«CMFamily».«exists_periodLattice_eq» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_CMFamily_exists_periodLattice_eq_88865a63fd4f
