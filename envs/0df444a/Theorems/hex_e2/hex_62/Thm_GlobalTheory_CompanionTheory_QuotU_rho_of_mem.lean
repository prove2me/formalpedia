-- Prove2me | Theorems.hex_e2.hex_62.Thm_GlobalTheory_CompanionTheory_QuotU_rho_of_mem
-- name    : GlobalTheory.CompanionTheory.QuotU.rho_of_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:04:49.839578+00:00
-- url     : https://prove2.me/theorems/e262f665-2f8b-47dd-ba43-4961b874b31a
-- title:
--   Quot U: rho of mem
-- statement:
--   The Quot U construction uses the rho of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentHeckeSupport.lean#L75-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentHeckeSupport.lean#L75-L83

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_d1.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableT2LocalField
import Definitions.hex_e5.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentHeckeSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory PositivityTheory.Rg.Tf.Loc
open scoped ENNReal Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotU
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [MeasurableSpace G] [BorelSpace G]

theorem GlobalTheory.CompanionTheory.QuotU.rho_of_mem {H U : Subgroup G} {μH : Measure H} {Rp : Set G}
    (huniq : ∀ r ∈ Rp, ∀ r' ∈ Rp, (∃ h ∈ H, ∃ κ ∈ U, r' = h * r * κ) → r = r')
    {r x : G} (hr : r ∈ Rp) (hx : x ∈ coset U r) :
    rho μH U Rp x = (μH (conjSet H U r))⁻¹ := by sorry
