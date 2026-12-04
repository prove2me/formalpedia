-- Prove2me | Theorems.hex_e7.hex_cc.Thm_GlobalTheory_VacuumUnique_vacuum_unique
-- name    : GlobalTheory.VacuumUnique.vacuum_unique
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:00:43.7879+00:00
-- url     : https://prove2.me/theorems/e7cc888a-7df9-5af8-9712-9f603e791536
-- title:
--   Vacuum Unique: vacuum unique
-- statement:
--   The Vacuum Unique construction uses the vacuum unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OddEigenvectorUniqueUpToUnit.lean#L16-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OddEigenvectorUniqueUpToUnit.lean#L16-L31

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_bc.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOne
import Definitions.hex_c6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpanRationalTranslatesVacuum
import Definitions.hex_a3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApplyAt0Smul
import Definitions.hex_5d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaPullbackConstantSqEqDet
import Definitions.hex_89.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddEigenvectorUniqueUpToUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField Polynomial
open scoped Pointwise nonZeroDivisors
open Formalism.L2.Host (HChar embTau)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.FunObj GlobalTheory.FunObj.SqNum
open GlobalTheory GlobalTheory.VacuumUnique

theorem GlobalTheory.VacuumUnique.vacuum_unique : ∀ {D : D7}, Inp D → ∀ {cc : Ideal (𝓞 D.host.K)} {δ t0 : ℂ}, Crv D cc δ → ∀ {N N' : ℕ} {e₁ e₂ : VC D N N' → ℂ}, oddE0 D cc δ t0 N N' e₁ → oddE0 D cc δ t0 N N' e₂ → e₁ ≠ 0 → ∃ κ : ℂ, ‖κ‖ = 1 ∧ e₂ = κ • e₁ := by sorry
