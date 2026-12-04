-- Prove2me | Theorems.hex_fa.hex_25.Thm_GlobalTheory_LiftAgrees_levAgrees_mul
-- name    : GlobalTheory.LiftAgrees.levAgrees_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:25:00.181029+00:00
-- url     : https://prove2.me/theorems/fa25ff8d-240e-5ab7-938c-35f38e8e0870
-- title:
--   Lift Agrees: lev Agrees mul
-- statement:
--   The Lift Agrees construction uses the lev Agrees mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevAgreesOfIsLift.lean#L68-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevAgreesOfIsLift.lean#L68-L81

import Mathlib
import Definitions.hex_a7.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasWitness
import Definitions.hex_04.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCharacterEmbeddingCompat
import Definitions.hex_d5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceLatticeFractionalMultipleAgree
import Definitions.hex_0b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPrincipalLevelSubgroupOpen
import Definitions.hex_49.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PrincipalLevelEqHalfMarkingStabilizer
import Definitions.hex_32.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevAgreesOfIsLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.FrameEquiv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LiftAgrees
open Formalism.IndefR Formalism.L2.DIV
variable {D : D7}

theorem GlobalTheory.LiftAgrees.levAgrees_mul {V : HSp D} {La : Type} [AddCommGroup La] [Module (𝓞 D.host.E) La]
    {ι : La →ₗ[𝓞 D.host.E] (Fin V.rank → D.host.E)} (hι : LatEmb V ι) {M : ℕ} {Mh : Ideal (𝓞 D.host.E)}
    {κ u : GA D V} {lev : La →ₗ[𝓞 D.host.E] La} (hκ : GlobalTheory.Member.FinCong V 1 κ) (hu : GlobalTheory.Member.FinCong V M u)
    (h : GlobalTheory.IndefiniteRowSideFullHecke.GeneralDiagonalMatrix.LevAgrees V ι M Mh κ lev) : GlobalTheory.IndefiniteRowSideFullHecke.GeneralDiagonalMatrix.LevAgrees V ι M Mh (κ * u) lev := by sorry
