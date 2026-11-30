-- Prove2me | Theorems.hex_e0.hex_1d.Thm_CrystallineSemistableComparison_Auxfm_surj_stage
-- name    : CrystallineSemistableComparison.Auxfm.surj_stage
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:46:52.738368+00:00
-- url     : https://prove2.me/theorems/e01df164-d340-570e-9a72-28821dd95201
-- title:
--   Auxfm: surj stage
-- statement:
--   The Auxfm construction uses the surj stage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/DoubleComplexMapMemTotal.lean#L240-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/DoubleComplexMapMemTotal.lean#L240-L253

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_7f.hex_60.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DoubleComplexMapMemTotal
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
open CrystallineSemistableComparison CrystallineSemistableComparison.Auxfm
variable {R : Type} [CommRing R] {K : DCx.{w} R} {L : DCx.{w'} R}

theorem CrystallineSemistableComparison.Auxfm.surj_stage (φ : DCx.Hom K L (RingHom.id R)) (s : R) (n : ℕ)
    (hS : ∀ p q, p + q = n → SurjUpTo s ((φ.col p).mapH q))
    (hI : ∀ p q, p + q = n + 1 → InjUpTo s ((φ.col p).mapH q))
    (y : ∀ p q, L.X p q) (hy : y ∈ L.T n) (hDy : L.D y = 0) :
    ∀ k, k ≤ n + 1 → ∃ a ∈ K.T n, ∃ w ∈ Bf L n, Sup L k (s ^ (2 * k) • y - Φ φ a - w) ∧ Sup K k (K.D a) := by sorry
