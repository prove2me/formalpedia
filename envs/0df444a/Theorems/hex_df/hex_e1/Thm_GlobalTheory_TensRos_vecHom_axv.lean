-- Prove2me | Theorems.hex_df.hex_e1.Thm_GlobalTheory_TensRos_vecHom_axv
-- name    : GlobalTheory.TensRos.vecHom_axv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:41:58.771275+00:00
-- url     : https://prove2.me/theorems/dfe10c00-7f70-56bf-a0a6-fe3f89fa6b34
-- title:
--   Tens Ros: vec Hom axv
-- statement:
--   The Tens Ros construction uses the vec Hom axv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RosatiGeneratorTensorPowerCorrespondsFormalSum.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RosatiGeneratorTensorPowerCorrespondsFormalSum.lean#L35-L39

import Mathlib
import Definitions.hex_cc.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosVec
import Definitions.hex_7c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedGeneratorUniqueGlobalFunctionsBaseStatement
import Definitions.hex_f6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiGeneratorTensorPowerCorrespondsFormalSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.TensRos
open GlobalTheory.TensBal GlobalTheory.TensAct
variable {R : Type} [CommRing R] [IsDomain R] {D D' : DegPre R} {r : ℕ} {W : Matrix (Fin r) (Fin r) ℤ}

theorem GlobalTheory.TensRos.vecHom_axv (T : Tens D D' W) (A : Matrix (Fin r) (Fin r) ℤ) (i : Fin r) :
    vecHom T (axv A i) = fst D'.P.A D'.P.A ≫ matAct T A ≫ T.pr i := by sorry
