-- Prove2me | Theorems.hex_f2.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isAlgebraic_segreLift_09183572614d
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isAlgebraic_segreLift_09183572614d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:33:47.92327+00:00
-- url     : https://prove2.me/theorems/f2f0e322-aa07-59b0-b00a-477e8d239b32
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Algebraic segre Lift 09183572614d: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Algebraic segre L
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Algebraic segre Lift 09183572614d construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Algebraic segre Lift 09183572614d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/RingKrullDimSegreLift.lean#L31-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/RingKrullDimSegreLift.lean#L31-L76

import Mathlib
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_0f.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailTer
import Definitions.hex_28.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RingKrullDimSegreLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsRelevant)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
noncomputable section
variable {F : Type} [Field F] {K : Type} [Fintype K] {ι : K → Type}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isAlgebraic_segreLift_09183572614d (W : Ideal (MRing ι F)) [W.IsPrime] (hrel : IsRelevant W) :
    letI := segreLiftAlgebra W
    Algebra.IsAlgebraic (MRing (segreIdx ι) F ⧸ RingHom.ker (segreLiftMap ι F W))
      (Polynomial (MRing ι F ⧸ W)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«isAlgebraic_segreLift» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isAlgebraic_segreLift_09183572614d
