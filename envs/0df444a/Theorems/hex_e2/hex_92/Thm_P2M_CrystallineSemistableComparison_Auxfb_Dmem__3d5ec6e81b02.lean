-- Prove2me | Theorems.hex_e2.hex_92.Thm_P2M_CrystallineSemistableComparison_Auxfb_Dmem__3d5ec6e81b02
-- name    : P2M_CrystallineSemistableComparison_Auxfb_Dmem__3d5ec6e81b02
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:40:09.957626+00:00
-- url     : https://prove2.me/theorems/e292d6f2-a1d6-4a01-9a2e-ab40f49f50c8
-- title:
--   P2 M Crystalline Semistable Comparison Auxfb Dmem  3d5ec6e81b02: P2 M Crystalline Semistable Comparison Auxfb Dmem  3d5ec6e81b02
-- statement:
--   The P2 M Crystalline Semistable Comparison Auxfb Dmem  3d5ec6e81b02 construction uses the P2 M Crystalline Semistable Comparison Auxfb Dmem  3d5ec6e81b02 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/DcColSurj.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/DcColSurj.lean#L17-L24

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_77.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TotalComplexFlipIsomorphismStatement
import Definitions.hex_81.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatTransUpToSqPullbackStatement
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.Auxfb
variable {R : Type} [CommRing R]

theorem P2M_CrystallineSemistableComparison_Auxfb_Dmem__3d5ec6e81b02 (K : DCx.{w} R) (N : ℕ) (y : ∀ p q, K.X p q) (hy : ∀ p q, p + q + 1 ≠ N → y p q = 0) :
    K.D y ∈ K.T N := by sorry

alias «CrystallineSemistableComparison».«Auxfb».«Dmem'» := P2M_CrystallineSemistableComparison_Auxfb_Dmem__3d5ec6e81b02
