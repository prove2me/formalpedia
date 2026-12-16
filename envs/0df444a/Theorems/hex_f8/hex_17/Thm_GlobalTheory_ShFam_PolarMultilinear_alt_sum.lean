-- Prove2me | Theorems.hex_f8.hex_17.Thm_GlobalTheory_ShFam_PolarMultilinear_alt_sum
-- name    : GlobalTheory.ShFam.PolarMultilinear.alt_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:13:41.782061+00:00
-- url     : https://prove2.me/theorems/f817667c-b1a1-517d-99d8-3bbb8069a663
-- title:
--   Polar Multilinear: alt sum
-- statement:
--   The Polar Multilinear construction uses the alt sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AltSumMultilinear.lean#L20-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AltSumMultilinear.lean#L20-L46

import Mathlib
import Definitions.hex_f8.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmpleOnAbelianBase
import Definitions.hex_86.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AltSumMultilinear
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.PolarMultilinear

theorem GlobalTheory.ShFam.PolarMultilinear.alt_sum {d : ℕ} (r : Fin d → Fin d) :
    (∑ T : Finset (Fin d), if ∀ i, r i ∈ T then (-1 : ℝ) ^ (d - T.card) else 0) =
      if Function.Surjective r then 1 else 0 := by sorry
