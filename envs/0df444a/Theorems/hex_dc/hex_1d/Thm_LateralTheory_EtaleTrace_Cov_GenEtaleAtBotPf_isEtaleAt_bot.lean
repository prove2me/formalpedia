-- Prove2me | Theorems.hex_dc.hex_1d.Thm_LateralTheory_EtaleTrace_Cov_GenEtaleAtBotPf_isEtaleAt_bot
-- name    : LateralTheory.EtaleTrace.Cov.GenEtaleAtBotPf.isEtaleAt_bot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:59:40.818839+00:00
-- url     : https://prove2.me/theorems/dc1d3224-526b-52ed-bbf6-f63ba45a1479
-- title:
--   Gen Etale At Bot Pf: is Etale At bot
-- statement:
--   The Gen Etale At Bot Pf construction uses the is Etale At bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenEtaleAtBotPf.lean#L26-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenEtaleAtBotPf.lean#L26-L37

import Definitions.hex_37.hex_5e.Def_Development_EtaleCohomology_EtaleTrace_GenEtalePfData
import Definitions.hex_91.hex_9f.Def_Development_EtaleCohomology_EtaleTrace_GenEtaleAtBotPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov LateralTheory.EtaleTrace.Cov.GenEtaleAtBotPf

theorem LateralTheory.EtaleTrace.Cov.GenEtaleAtBotPf.isEtaleAt_bot {A B K : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra A B] [Module.Finite A B] (hinj : Function.Injective (algebraMap A B))
    [Field K] [Algebra B K] [IsFractionRing B K] [Algebra A K] [IsScalarTower A B K]
    [Algebra.FormallyUnramified A K] :
    ∃ _ : (⊥ : Ideal B).IsPrime, Algebra.IsEtaleAt A (⊥ : Ideal B) := by sorry
