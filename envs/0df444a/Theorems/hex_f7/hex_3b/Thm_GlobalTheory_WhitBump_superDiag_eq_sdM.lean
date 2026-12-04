-- Prove2me | Theorems.hex_f7.hex_3b.Thm_GlobalTheory_WhitBump_superDiag_eq_sdM
-- name    : GlobalTheory.WhitBump.superDiag_eq_sdM
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:53:32.688648+00:00
-- url     : https://prove2.me/theorems/f73bcdb4-02af-59ea-8320-88d02f677225
-- title:
--   Whit Bump: super Diag eq sd M
-- statement:
--   The Whit Bump construction uses the super Diag eq sd M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperDiagEqSdM.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperDiagEqSdM.lean#L25-L26

import Mathlib
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_ee.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperDiagEqSdM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep Matrix MeasureTheory
open GlobalTheory GlobalTheory.WhitBump
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

theorem GlobalTheory.WhitBump.superDiag_eq_sdM {R : Type} [CommRing R] (g : GL (Fin n) R) :
    GlobalTheory.Whittaker.superDiag g = sdM (g : Matrix (Fin n) (Fin n) R) := by sorry
