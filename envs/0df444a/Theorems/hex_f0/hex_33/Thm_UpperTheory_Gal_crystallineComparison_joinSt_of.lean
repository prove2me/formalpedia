-- Prove2me | Theorems.hex_f0.hex_33.Thm_UpperTheory_Gal_crystallineComparison_joinSt_of
-- name    : UpperTheory.Gal.crystallineComparison.joinSt_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:05:36.164277+00:00
-- url     : https://prove2.me/theorems/f0330487-275d-5051-9e3d-c86cea3b4e07
-- title:
--   crystalline Comparison: join St of
-- statement:
--   The crystalline Comparison construction uses the join St of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/AdmissibleOfCrystalline.lean#L76-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/AdmissibleOfCrystalline.lean#L76-L82

import Mathlib
import Definitions.hex_57.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_GenericScale
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_2b.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_AdmissibleOfCrystalline
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst TensorProduct Module Matrix
open scoped Formalism.Per
open UpperTheory UpperTheory.Gal UpperTheory.Gal.crystallineComparison

theorem UpperTheory.Gal.crystallineComparison.joinSt_of (h1 : JoinAbs) (h2 : BoundSt) (h3 : StOfCr) (h4 : AnnTied) : JoinSt := by sorry
