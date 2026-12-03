-- Prove2me | Theorems.hex_f1.hex_00.Thm_P2M_GroundTheory_Heights__Heights_ProjectiveLineSections_inner_eq_0b2ef9fd3fc5
-- name    : P2M_GroundTheory_Heights__Heights_ProjectiveLineSections_inner_eq_0b2ef9fd3fc5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T02:32:48.731143+00:00
-- url     : https://prove2.me/theorems/f100fb75-8cab-5694-a061-e7c4b2031746
-- title:
--   P2 M Ground Theory Heights  Heights Projective Line Sections inner eq 0b2ef9fd3fc5: P2 M Ground Theory Heights  Heights Projective Line Sections inner eq 0b2ef9fd3fc5
-- statement:
--   The P2 M Ground Theory Heights  Heights Projective Line Sections inner eq 0b2ef9fd3fc5 construction uses the P2 M Ground Theory Heights  Heights Projective Line Sections inner eq 0b2ef9fd3fc5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MonomialBases/ProjectiveLineSections.lean#L62-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MonomialBases/ProjectiveLineSections.lean#L62-L69

import Mathlib
import Definitions.hex_82.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization
import Definitions.hex_ed.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeExact
import Definitions.hex_b1.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_MonomialBases_ProjectiveLineSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry NumberField TensorProduct GroundTheory.Arith.SchemeCoh Matrix
open ProjScheme SectionsLatticeFS
noncomputable section
open GroundTheory.Heights₂.Heights.ProjectiveLineSections
variable (hfin : SectionsLattice.Finite.Statement) (hl2 : SectionsLattice.L2.Statement)
  (hflat : PNFlat.Statement.{0}) (hred : PNReduced.Statement.{0})
  (hf : FSContinuousFrame.Statement.{0}) (hc : FSNormConj.Statement.{0})
  (hs : FSFullSupport.Statement) (hci : FSConjInvariant.Statement)

theorem P2M_GroundTheory_Heights__Heights_ProjectiveLineSections_inner_eq_0b2ef9fd3fc5 (n : ℕ) (σ : ℚ →+* ℂ) (t u : Fibre σ ((self (𝓞 ℚ) 1).H0 (twistN (𝓞 ℚ) 1 n))) :
    ((bundle hfin hl2 hflat hred hf hc hs hci n).metric.form σ).inner t u =
      fubiniStudyL2Inner ℚ n (CP.fsMeasure 1) σ t u := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ProjectiveLineSections».«inner_eq» := P2M_GroundTheory_Heights__Heights_ProjectiveLineSections_inner_eq_0b2ef9fd3fc5
