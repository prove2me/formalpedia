-- Prove2me | Theorems.hex_ec.hex_4e.Thm_Formalism_MainNotions_ColumnSystems_Pf_span_eq_Yjt
-- name    : Formalism.MainNotions.ColumnSystems.Pf.span_eq_Yjt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:13:32.609786+00:00
-- url     : https://prove2.me/theorems/ec4ef516-5a0c-59b1-affe-7669f76b1f32
-- title:
--   Pf: span eq Yjt
-- statement:
--   The Pf construction uses the span eq Yjt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CardEqChainSum.lean#L333-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CardEqChainSum.lean#L333-L359

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_9c.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CardEqChainSum
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.MainNotions.ColumnSystems.Pf.span_eq_Yjt [CharZero (KK O)] (LL : ChainLetters N) (hli : LinearIndependent O (psiR (r := r) O LL))
    (hrange : Submodule.span O (Set.range (psiR (r := r) O LL)) = Pol O r LL.deg)
    {q : ℕ} (J : Fin q → ℕ) (M : Fin q → WithTop ℤ)
    (hC1 : ∀ (k : Fin q) (G : MvPolynomial (Fin N × Fin r) O), G ∈ Pol O r LL.deg →
      (MvPolynomial.map (algebraMap O (KK O)) G ∈ YCond (KK O) (r := r) LL (J k) (M k) ↔
        G ∈ Submodule.span O (psiR O LL '' sK LL J M k))) :
    Submodule.span (KK O) (psiR (KK O) LL '' sAll LL J M) = Yjt (KK O) (r := r) LL J M := by sorry
