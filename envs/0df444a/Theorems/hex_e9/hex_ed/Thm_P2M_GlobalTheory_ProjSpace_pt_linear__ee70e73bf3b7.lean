-- Prove2me | Theorems.hex_e9.hex_ed.Thm_P2M_GlobalTheory_ProjSpace_pt_linear__ee70e73bf3b7
-- name    : P2M_GlobalTheory_ProjSpace_pt_linear__ee70e73bf3b7
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:16:57.464663+00:00
-- url     : https://prove2.me/theorems/e9ed0767-db37-50b1-978b-b89adbcf30f4
-- title:
--   P2 M Global Theory Proj Space pt linear  ee70e73bf3b7: P2 M Global Theory Proj Space pt linear  ee70e73bf3b7
-- statement:
--   The P2 M Global Theory Proj Space pt linear  ee70e73bf3b7 construction uses the P2 M Global Theory Proj Space pt linear  ee70e73bf3b7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsProjOverCompOfIsClosedImmersion.lean#L668-L684
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsProjOverCompOfIsClosedImmersion.lean#L668-L684

import Mathlib
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_60.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverOfIsPullback
import Definitions.hex_72.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionSigmaDesc
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi (LB)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG IsProjOver)
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.ProjFrac
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ProjSpace
variable {R : Type} [CommRing R] {N : ℕ} {A B : Type} [CommRing A] [CommRing B] {Y Z : Scheme.{0}}
variable (I : HomogeneousIdeal (grading R N))

theorem P2M_GlobalTheory_ProjSpace_pt_linear__ee70e73bf3b7 {M : ℕ} {e : Fin (N + 1) → Fin (M + 1)} (he : Function.Injective e) (c : R →+* A)
    (v : Fin (N + 1) → A) (hv : Ideal.span (Set.range v) = ⊤)
    (hw : Ideal.span (Set.range (Function.extend e v 0)) = ⊤) :
    pt c v hv ≫ linearι R he = pt c (Function.extend e v 0) hw := by sorry

alias «GlobalTheory».«ProjSpace».«pt_linearι» := P2M_GlobalTheory_ProjSpace_pt_linear__ee70e73bf3b7
