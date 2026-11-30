-- Prove2me | Theorems.hex_e6.hex_3f.Thm_GlobalTheory_CompanionTheory_PAlgNat_mapAcr_expand
-- name    : GlobalTheory.CompanionTheory.PAlgNat.mapAcr_expand
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:49:37.831136+00:00
-- url     : https://prove2.me/theorems/e63fd23e-7f7e-551b-901f-9ffbf1315d5f
-- title:
--   PAlg Nat: map Acr expand
-- statement:
--   The PAlg Nat construction uses the map Acr expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctorialityOfPeriodRingMaps.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctorialityOfPeriodRingMaps.lean#L21-L25

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_d3.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctorialityOfPeriodRingMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PAlgNat
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.PAlgNat.mapAcr_expand {A B : PAlg l} (f : A ⟶ B) (c : ℕ →₀ A.A) :
    mapAcr f 1 (A.expand c) = B.expand (c.mapRange (Hom.f f) (map_zero _)) := by sorry
