-- Prove2me | Theorems.hex_ed.hex_77.Thm_GlobalTheory_PD_FibFin_finite_quot
-- name    : GlobalTheory.PD.FibFin.finite_quot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T00:18:26.34149+00:00
-- url     : https://prove2.me/theorems/ed77d6b7-2266-514a-ae6d-9feb3152c50d
-- title:
--   Fib Fin: finite quot
-- statement:
--   The Fib Fin construction uses the finite quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FibFiniteAndSep.lean#L50-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FibFiniteAndSep.lean#L50-L70

import Mathlib
import Definitions.hex_4a.hex_86.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TcoMem
import Definitions.hex_d9.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAffCoverSpec
import Definitions.hex_92.hex_44.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ToPtIdPtBijective
import Definitions.hex_f9.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAffineOpenRingPolynomialEquiv
import Definitions.hex_23.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FibFiniteAndSep
import Theorems.hex_5d.hex_7f.Thm_GlobalTheory_HeckeVal_finite_quot
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechDR GlobalTheory.PD KaehlerDifferential
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PD GlobalTheory.PD.FibFin
variable (k : Type) [Field k] {F : Type} (K : Type) [Field F] [Field K] [Algebra k F] [Algebra k K] [Algebra F K]
  [IsScalarTower k F K] {d : ℕ} (x : Fin (d + 1) → F)

theorem GlobalTheory.PD.FibFin.finite_quot (h : IsFinCover k K x) : Module.Finite k (rB k K x {0} ⧸ coordIdeal k K x) := by sorry
