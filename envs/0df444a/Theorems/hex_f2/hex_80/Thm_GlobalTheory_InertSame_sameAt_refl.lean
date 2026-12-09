-- Prove2me | Theorems.hex_f2.hex_80.Thm_GlobalTheory_InertSame_sameAt_refl
-- name    : GlobalTheory.InertSame.sameAt_refl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T18:10:00.099661+00:00
-- url     : https://prove2.me/theorems/f28001b4-9b36-5caf-8b68-b111a71b7614
-- title:
--   Inert Same: same At refl
-- statement:
--   The Inert Same construction uses the same At refl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowsLiftsHeckeOperatorsCommute.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowsLiftsHeckeOperatorsCommute.lean#L27-L29

import Mathlib
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
import Definitions.hex_b7.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalUnitaryExchangeUnimodularLatticesInerStatement
import Definitions.hex_2b.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertPathCardCommLatticePathsStatement
import Definitions.hex_d6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowsLiftsHeckeOperatorsCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
open Formalism.L2.Col Formalism.HermitianLatticesTheory
open GlobalTheory GlobalTheory.InertSame
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}

theorem GlobalTheory.InertSame.sameAt_refl (Q : HeightOneSpectrum (𝓞 E)) (A : Submodule (𝓞 E) (Sp E n)) : SameAt Q A A := by sorry
