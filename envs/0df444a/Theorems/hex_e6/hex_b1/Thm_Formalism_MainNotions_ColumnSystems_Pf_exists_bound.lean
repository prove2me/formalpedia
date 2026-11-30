-- Prove2me | Theorems.hex_e6.hex_b1.Thm_Formalism_MainNotions_ColumnSystems_Pf_exists_bound
-- name    : Formalism.MainNotions.ColumnSystems.Pf.exists_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:56:52.386624+00:00
-- url     : https://prove2.me/theorems/e6b19bea-af32-52c5-b67f-25b431269274
-- title:
--   Pf: exists bound
-- statement:
--   The Pf construction uses the exists bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CardEqChainSum.lean#L250-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CardEqChainSum.lean#L250-L255

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_9c.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CardEqChainSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.PolBridge
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {N r : ℕ} [NeZero r]

theorem Formalism.MainNotions.ColumnSystems.Pf.exists_bound {Lt : Letters (Fin N)} {B : Fin N → ℕ} [Finite (TIdx r N Lt B)] :
    ∃ Bd : ℤ, ∀ (P : PPath r N Lt B) (I : ℤ → Finset (Fin r)), IsSt P.mu I →
      ∀ i a, -Bd ≤ P.mu i a ∧ P.mu i a ≤ Bd := by sorry
