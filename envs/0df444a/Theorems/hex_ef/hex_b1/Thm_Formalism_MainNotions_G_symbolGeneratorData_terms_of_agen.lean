-- Prove2me | Theorems.hex_ef.hex_b1.Thm_Formalism_MainNotions_G_symbolGeneratorData_terms_of_agen
-- name    : Formalism.MainNotions.G.symbolGeneratorData.terms_of_agen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:56:47.863928+00:00
-- url     : https://prove2.me/theorems/efb17db1-148a-5d7f-a8f3-fc18628365de
-- title:
--   symbol Generator Data: terms of agen
-- statement:
--   The symbol Generator Data construction uses the terms of agen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/FixedSymbolFactorIntegral.lean#L121-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/FixedSymbolFactorIntegral.lean#L121-L146

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_ce.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_FixedSymbolFactorIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {p n' r K : ℕ} [Fact p.Prime] [NeZero n'] [NeZero r] [NeZero K] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra (WF p n') O] (X : Ctx p n' r K O)
local notation "PP" => MvPolynomial (TV n' (r + K)) (KK O)

theorem Formalism.MainNotions.G.symbolGeneratorData.terms_of_agen (c' o : ℕ) {W : PP} (hW : W ∈ AddSubmonoid.closure (bc_agen X.S.w X.Fr X.Q X.g o 0)) :
    ∃ l : List (Term n' (r + K) O), (∀ τ ∈ l, τ.Valid p n' X.S.w n' r X.Q X.g ∧ τ.InTops X.Fr ∧ o ≤ τ.level) ∧
      W * X.fixedSymbolFactor c' = (l.map fun τ => τ.sym p n' X.S.w X.Fr X.hH.2.2.1 X.g c' ((2 * X.Q + 3) * c') c').sum := by sorry
