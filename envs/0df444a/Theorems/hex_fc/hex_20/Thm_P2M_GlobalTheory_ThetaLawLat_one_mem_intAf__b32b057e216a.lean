-- Prove2me | Theorems.hex_fc.hex_20.Thm_P2M_GlobalTheory_ThetaLawLat_one_mem_intAf__b32b057e216a
-- name    : P2M_GlobalTheory_ThetaLawLat_one_mem_intAf__b32b057e216a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:50:33.642867+00:00
-- url     : https://prove2.me/theorems/fc20cd7e-3916-5587-9e08-955b85c38b44
-- title:
--   P2 M Global Theory Theta Law Lat one mem int Af  b32b057e216a: P2 M Global Theory Theta Law Lat one mem int Af  b32b057e216a
-- statement:
--   The P2 M Global Theory Theta Law Lat one mem int Af  b32b057e216a construction uses the P2 M Global Theory Theta Law Lat one mem int Af  b32b057e216a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRationalFrameCoordsOfMemTorusLattice.lean#L55-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRationalFrameCoordsOfMemTorusLattice.lean#L55-L56

import Mathlib
import Definitions.hex_7f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHermitianFormScaledCoordinateEq
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_bd.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsSemicharacterCompletedSelfDualLattice
import Definitions.hex_38.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeImageRationalHomLattice
import Definitions.hex_65.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalFrameCoordsOfMemTorusLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ThetaLawLat
variable {D : D7}

theorem P2M_GlobalTheory_ThetaLawLat_one_mem_intAf__b32b057e216a : (1 : Af D.host.F) ∈ intAf D.host.F := by sorry

alias «GlobalTheory».«ThetaLawLat».«one_mem_intAf'» := P2M_GlobalTheory_ThetaLawLat_one_mem_intAf__b32b057e216a
