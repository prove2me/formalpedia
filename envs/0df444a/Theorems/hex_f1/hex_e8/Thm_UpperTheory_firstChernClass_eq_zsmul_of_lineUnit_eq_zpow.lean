-- Prove2me | Theorems.hex_f1.hex_e8.Thm_UpperTheory_firstChernClass_eq_zsmul_of_lineUnit_eq_zpow
-- name    : UpperTheory.firstChernClass_eq_zsmul_of_lineUnit_eq_zpow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T00:30:50.135468+00:00
-- url     : https://prove2.me/theorems/f1e866a3-ca8e-5df5-8b78-1a6cdac25f12
-- title:
--   Upper Theory: first Chern Class eq zsmul of line Unit eq zpow
-- statement:
--   The Upper Theory construction uses the first Chern Class eq zsmul of line Unit eq zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/FirstChernClassEqZsmulOfLineUnitEqZpow.lean#L25-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/FirstChernClassEqZsmulOfLineUnitEqZpow.lean#L25-L43

import Definitions.hex_93.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_LineUnitBunF
import Definitions.hex_3f.hex_86.Def_Development_AutomorphicArithmetic_WhittakerHecke_FirstChernClassEqZsmulOfLineUnitEqZpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CrystallineSemistableComparison CrystallineSemistableComparison.Onto Simplicial UpperTheory.Gal.KunnethLefschetz UpperTheory.Gal.KunnethLefschetz.G

theorem UpperTheory.firstChernClass_eq_zsmul_of_lineUnit_eq_zpow :
    DivisorAdditivity → ∀ (q : ℕ) [NeZero q] {E : Spc} (L M : E ⟶ ofCat (glCat 1)) (ε : ℤˣ), Inv q E →
        (∀ (U : Scheme.{0}) (y : Sx E 1 U), lineUnit L y = lineUnit M y ^ (ε : ℤ)) → c1 q L = (ε : ℤ) • c1 q M := by sorry
