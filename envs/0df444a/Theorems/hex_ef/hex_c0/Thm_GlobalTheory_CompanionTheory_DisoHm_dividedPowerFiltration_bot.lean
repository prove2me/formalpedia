-- Prove2me | Theorems.hex_ef.hex_c0.Thm_GlobalTheory_CompanionTheory_DisoHm_dividedPowerFiltration_bot
-- name    : GlobalTheory.CompanionTheory.DisoHm.dividedPowerFiltration_bot
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:37:35.282076+00:00
-- url     : https://prove2.me/theorems/efc066dd-70b8-5206-be4b-4a580a6e8ca6
-- title:
--   Diso Hm: divided Power Filtration bot
-- statement:
--   The Diso Hm construction uses the divided Power Filtration bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemBiInf.lean#L11-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemBiInf.lean#L11-L33

import Mathlib
import Definitions.hex_c1.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulMPull
import Definitions.hex_aa.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartLiftTensorCompatStatement
import Definitions.hex_95.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBiInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Diso GlobalTheory.CompanionTheory.DisoHm
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DisoHm

theorem GlobalTheory.CompanionTheory.DisoHm.dividedPowerFiltration_bot {B : Type} [CommRing B] {J : Ideal B} (δ : DividedPowers J) (hJ : J = ⊥) {r : ℕ} (hr : 1 ≤ r) :
    pdP δ r = ⊥ := by sorry
