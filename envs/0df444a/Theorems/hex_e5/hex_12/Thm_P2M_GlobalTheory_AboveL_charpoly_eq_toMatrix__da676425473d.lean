-- Prove2me | Theorems.hex_e5.hex_12.Thm_P2M_GlobalTheory_AboveL_charpoly_eq_toMatrix__da676425473d
-- name    : P2M_GlobalTheory_AboveL_charpoly_eq_toMatrix__da676425473d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:14:12.322385+00:00
-- url     : https://prove2.me/theorems/e512978d-0640-5acc-9b5b-cd0717e9f385
-- title:
--   P2 M Global Theory Above L charpoly eq to Matrix  da676425473d: P2 M Global Theory Above L charpoly eq to Matrix  da676425473d
-- statement:
--   The P2 M Global Theory Above L charpoly eq to Matrix  da676425473d construction uses the P2 M Global Theory Above L charpoly eq to Matrix  da676425473d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CharPolEqOfDegNeZero.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CharPolEqOfDegNeZero.lean#L42-L44

import Mathlib
import Definitions.hex_5e.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RestrictsSelf
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_90.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConjOnInterQuadraticKernelsOfTraceEq
import Definitions.hex_50.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharPolEqOfDegNeZero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.AboveL
open GlobalTheory GlobalTheory.AboveL

theorem P2M_GlobalTheory_AboveL_charpoly_eq_toMatrix__da676425473d {n : ℕ} (f : Module.End ℂ (Fin n → ℂ)) :
    f.charpoly = (LinearMap.toMatrix' f).charpoly := by sorry

alias «GlobalTheory».«AboveL».«charpoly_eq_toMatrix'» := P2M_GlobalTheory_AboveL_charpoly_eq_toMatrix__da676425473d
