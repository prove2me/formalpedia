-- Prove2me | Theorems.hex_dd.hex_70.Thm_GlobalTheory_HilbAff_isSheaf_functor
-- name    : GlobalTheory.HilbAff.isSheaf_functor
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:15:11.366496+00:00
-- url     : https://prove2.me/theorems/dd709091-8699-461a-91b4-b35c219cc20c
-- title:
--   Hilb Aff: is Sheaf functor
-- statement:
--   The Hilb Aff construction uses the is Sheaf functor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertSchemeFunctorIsSheafZariski.lean#L97-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertSchemeFunctorIsSheafZariski.lean#L97-L166

import Mathlib
import Definitions.hex_ae.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapBcComp
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealSheafComapEqOfOpenCoverStatement
import Definitions.hex_a6.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealSheafDataExtOfOpenCoverStatement
import Definitions.hex_8a.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteFlatRankClosedSubschemeOfOpenCoverStatement
import Definitions.hex_ea.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertSchemeFunctorIsSheafZariski
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u
open GlobalTheory GlobalTheory.HilbAff

theorem GlobalTheory.HilbAff.isSheaf_functor (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (r : ℕ) :
    Presieve.IsSheaf Scheme.zariskiTopology (functor A B r) := by sorry
