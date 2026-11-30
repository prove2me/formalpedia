-- Prove2me | Theorems.hex_f4.hex_4b.Thm_GlobalTheory_HomFixNorm_gs_npow
-- name    : GlobalTheory.HomFixNorm.gs_npow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:03:11.958342+00:00
-- url     : https://prove2.me/theorems/f44b14b0-827a-55cd-8ef2-5c158b20be9a
-- title:
--   Hom Fix Norm: gs npow
-- statement:
--   The Hom Fix Norm construction uses the gs npow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsoNormalisationAtZeroSection.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsoNormalisationAtZeroSection.lean#L16-L18

import Definitions.hex_c8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordComp
import Definitions.hex_da.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsoNormalisationAtZeroSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat GlobalTheory.HomFixUniv
noncomputable section
open GlobalTheory GlobalTheory.HomFixNorm

theorem GlobalTheory.HomFixNorm.gs_npow {X Y : Scheme.{0}} (f : Y ⟶ X) (y : Y) (U : X.Opens) (h : f y ∈ U) (a : Γ(X, U)) (n : ℕ) :
    gs f y U (a ^ n) = gs f y U a ^ n := by sorry
