-- Prove2me | Theorems.hex_df.hex_49.Thm_GlobalTheory_CompanionTheory_HopfC_pulln_apply
-- name    : GlobalTheory.CompanionTheory.HopfC.pulln_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:02:26.694142+00:00
-- url     : https://prove2.me/theorems/df494be4-f746-561f-a72d-4125a875098a
-- title:
--   Hopf C: pulln apply
-- statement:
--   The Hopf C construction uses the pulln apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Cup1CoboundaryMemBoundaries.lean#L236-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Cup1CoboundaryMemBoundaries.lean#L236-L237

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R)
variable {F}
variable (F)
variable {F}
variable (F)
variable {F} {D : Type} [Category.{0} D] {G : D ⥤ CommAlgCat.{0} R}

theorem GlobalTheory.CompanionTheory.HopfC.pulln_apply (m : CoefMap (RingHom.id R) F G) (n : ℕ) (f : Cn F n) (c : Fin (n + 1) ⥤ D) :
    pulln m n f c = m.α (c.obj (Fin.last n)) (f (c ⋙ m.G)) := by sorry
