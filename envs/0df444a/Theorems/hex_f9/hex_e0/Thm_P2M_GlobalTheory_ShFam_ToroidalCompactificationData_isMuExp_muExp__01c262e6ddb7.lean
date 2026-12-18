-- Prove2me | Theorems.hex_f9.hex_e0.Thm_P2M_GlobalTheory_ShFam_ToroidalCompactificationData_isMuExp_muExp__01c262e6ddb7
-- name    : P2M_GlobalTheory_ShFam_ToroidalCompactificationData_isMuExp_muExp__01c262e6ddb7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:23:49.943295+00:00
-- url     : https://prove2.me/theorems/f9e0901e-3d5f-5e28-8df2-b26f5d8f73b2
-- title:
--   P2 M Global Theory Sh Fam Toroidal Compactification Data is Mu Exp mu Exp  01c262e6ddb7: P2 M Global Theory Sh Fam Toroidal Compactification Data is Mu Exp mu Exp  01c262e6ddb7
-- statement:
--   The P2 M Global Theory Sh Fam Toroidal Compactification Data is Mu Exp mu Exp  01c262e6ddb7 construction uses the P2 M Global Theory Sh Fam Toroidal Compactification Data is Mu Exp mu Exp  01c262e6ddb7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MulPowLeRpow.lean#L139-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MulPowLeRpow.lean#L139-L139

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_81.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramBoundedByHodgeStatement
import Definitions.hex_d7.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjugatePointGramStatement
import Definitions.hex_02.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulPowLeRpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open scoped Topology ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.ToroidalCompactificationData
open GlobalTheory.ShFam.MuExp
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ}

theorem P2M_GlobalTheory_ShFam_ToroidalCompactificationData_isMuExp_muExp__01c262e6ddb7 (x : ToroidalCompactificationData s) : x.IsMuExp x.muExp := by sorry

alias «GlobalTheory».«ShFam».«ToroidalCompactificationData».«isMuExp_muExp'» := P2M_GlobalTheory_ShFam_ToroidalCompactificationData_isMuExp_muExp__01c262e6ddb7
